//! `nsolve`, with what it uses of `lambdify(..., modules=['mpmath'])` and
//! of mpmath's `findroot`.

use rsympy_core::ErrorKind::{NotImplementedError, TypeError, ValueError, ZeroDivisionError};
use rsympy_core::compare::{as_ordered_factors, as_ordered_terms};
use rsympy_core::error::{catch_kind, not_ported, raise, raise_ctx};
use rsympy_core::evalf::from_mpmath;
use rsympy_core::mul::keep_coeff;
use rsympy_core::numbers::as_mpf_val;
use rsympy_core::parsing::Obj;
use rsympy_core::power::pow_with;
use rsympy_core::{ClassId as C, ErrorKind, Expr, Tag, ops};
use rsympy_mpf::ctx::{self, Builtin, CtxConstant, CtxResult, Num, Value};
use rsympy_mpf::pynum;
use rsympy_num::{Int, Rational};

/// The starting points of [`nsolve`].
#[derive(Clone, Debug)]
pub enum X0 {
    One(Obj),
    Many(Vec<Obj>),
}

/// The arguments of [`nsolve`].
#[derive(Clone, Debug)]
pub struct NsolveArgs {
    /// `f`, a list of functions, or a one-row Matrix.
    pub f: Fs,
    pub fargs: Option<Fs>,
    pub x0: X0,
    /// Sets `mpmath.mp.dps`.
    pub prec: Option<i64>,
    /// None is `'secant'`.
    pub solver: Option<String>,
    pub tol: Option<Num>,
    pub verify: bool,
    pub maxsteps: Option<usize>,
}

/// One expression, or an iterable of them.
#[derive(Clone, Debug)]
pub enum Fs {
    One(Expr),
    /// `true` for a tuple, which is hashable.
    Many(Vec<Expr>, bool),
}

/// The variables with their values.
#[derive(Clone, Debug)]
pub enum NsolveResult {
    One(Expr, Expr),
    /// (`Matrix(values)` unless `dict=True`)
    Many(Vec<(Expr, Expr)>),
}

fn ok<T>(r: CtxResult<T>) -> T {
    r.unwrap_or_else(|e| raise_ctx(e))
}

/// `conserve_mpmath_dps`
struct ConserveDps(i64);

impl Drop for ConserveDps {
    fn drop(&mut self) {
        ctx::set_dps(self.0);
    }
}

/// `nsolve(f, [args,] x0, **kwargs)`
pub fn nsolve(args: &NsolveArgs) -> NsolveResult {
    let _conserve = ConserveDps(ctx::dps());
    if let Some(prec) = args.prec {
        ctx::set_dps(prec);
    }

    // interpret arguments
    if let Some(Fs::Many(fargs, _)) = &args.fargs
        && let X0::Many(x0) = &args.x0
        && x0.len() != fargs.len()
    {
        raise(
            TypeError,
            format!(
                "nsolve expected exactly {} guess vectors, got {}",
                fargs.len(),
                x0.len()
            ),
        );
    }
    let difference = |e: &Expr| {
        if e.is_cls(C::Equality) {
            e.arg(0) - e.arg(1)
        } else {
            e.clone()
        }
    };
    let f = match &args.f {
        Fs::One(f) => f,
        Fs::Many(f, _) => {
            let Some(fargs) = &args.fargs else {
                raise(TypeError, "nsolve expected 3 arguments, got 2");
            };
            let f: Vec<Expr> = f.iter().map(difference).collect();
            return nsolve_system(&f, fargs, args);
        }
    };
    // assume it's a SymPy expression
    let f = if f.is_cls(C::Equality) {
        difference(f)
    } else if f.is_Relational() {
        raise(TypeError, "nsolve cannot accept inequalities")
    } else {
        f.clone()
    };
    let syms = f.free_symbols();
    let not_one = || -> ! {
        raise(
            ValueError,
            "\nexpected a one-dimensional and numerical function",
        )
    };
    if syms.is_empty() && args.fargs.is_none() {
        raise(ErrorKind::KeyError, "'pop from an empty set'");
    }
    let [sym] = syms.as_slice() else { not_one() };
    match &args.fargs {
        None => {}
        Some(Fs::One(x)) if x == sym => {}
        // fargs[0]
        Some(Fs::One(x)) => raise(
            TypeError,
            format!("'{}' object is not subscriptable", x.class_name()),
        ),
        Some(Fs::Many(_, false)) => raise(TypeError, "unhashable type: 'list'"),
        Some(Fs::Many(v, true)) => match v.as_slice() {
            [x] if x == sym => {}
            [] => raise(ErrorKind::IndexError, "tuple index out of range"),
            [x, ..] if x == sym => not_ported("nsolve of a function with unused arguments"),
            _ => not_one(),
        },
    }

    // the function is much better behaved if there is no denominator
    // but sending the numerator is left to the user since sometimes
    // the function is better behaved when the denominator is present
    // e.g., issue 11768
    no_derivative(&f);
    let vars = std::slice::from_ref(sym);
    let call = |x: &[Value]| vec![eval(&f, vars, x).value()];
    let x = findroot(&call, None, args);
    NsolveResult::One(sym.clone(), from_mpmath(&x[0], ctx::prec()))
}

/// `nsolve` for a Matrix.
fn nsolve_system(f: &[Expr], fargs: &Fs, args: &NsolveArgs) -> NsolveResult {
    let Fs::Many(fargs, _) = fargs else {
        raise(TypeError, "object of type 'Symbol' has no len()")
    };
    if fargs.len() > f.len() {
        raise(
            NotImplementedError,
            "\nneed at least as many equations as variables",
        );
    }
    if !fargs.iter().all(|x| x.is_Symbol()) {
        not_ported("nsolve for something that is no Symbol");
    }
    // derive Jacobian
    let j: Vec<Vec<Expr>> = f
        .iter()
        .map(|fi| fargs.iter().map(|x| fi.diff(x)).collect())
        .collect();
    f.iter().chain(j.iter().flatten()).for_each(no_derivative);
    let call = |x: &[Value]| f.iter().map(|fi| eval(fi, fargs, x).value()).collect();
    let jacobian = |x: &[Value]| -> Vec<Vec<Value>> {
        j.iter()
            .map(|row| row.iter().map(|e| eval(e, fargs, x).value()).collect())
            .collect()
    };
    // solve the system numerically
    let x = findroot(&call, Some(&jacobian), args);
    let prec = ctx::prec();
    NsolveResult::Many(
        fargs
            .iter()
            .cloned()
            .zip(x.iter().map(|xi| from_mpmath(xi, prec)))
            .collect(),
    )
}

// ---------------------------------------------------------------------------
// lambdify

/// What the code that `MpmathPrinter` prints evaluates to.
#[derive(Clone)]
enum N {
    Int(Int),
    /// Python's `complex`; only small whole numbers.
    Complex(f64, f64),
    Val(Value),
}

impl N {
    /// The mpmath number that it becomes in an operation with one.
    fn value(&self) -> Value {
        match self {
            N::Int(i) => ctx::convert_int(i),
            N::Complex(re, im) => ok(ctx::convert(&Num::Complex(*re, *im))),
            N::Val(v) => v.clone(),
        }
    }

    /// As a Python `complex`.
    fn complex(&self) -> Option<(f64, f64)> {
        match self {
            N::Int(i) => i
                .as_i64()
                .filter(|i| i.abs() < 1 << 20)
                .map(|i| (i as f64, 0.0)),
            N::Complex(re, im) => Some((*re, *im)),
            N::Val(_) => None,
        }
    }
}

/// A `complex` with small enough numbers for the arithmetic to be exact.
fn small(re: f64, im: f64) -> N {
    if re.abs() >= 1048576.0 || im.abs() >= 1048576.0 {
        not_ported("nsolve: arithmetic of Python's complex");
    }
    N::Complex(re, im)
}

fn add(a: &N, b: &N) -> N {
    match (a, b) {
        (N::Int(a), N::Int(b)) => N::Int(a + b),
        (N::Val(_), _) | (_, N::Val(_)) => N::Val(ctx::add(&a.value(), &b.value())),
        _ => match (a.complex(), b.complex()) {
            (Some(a), Some(b)) => small(a.0 + b.0, a.1 + b.1),
            _ => not_ported("nsolve: arithmetic of Python's complex"),
        },
    }
}

fn mul(a: &N, b: &N) -> N {
    match (a, b) {
        (N::Int(a), N::Int(b)) => N::Int(a * b),
        (N::Val(_), _) | (_, N::Val(_)) => N::Val(ctx::mul(&a.value(), &b.value())),
        _ => match (a.complex(), b.complex()) {
            (Some(a), Some(b)) => small(a.0 * b.0 - a.1 * b.1, a.0 * b.1 + a.1 * b.0),
            _ => not_ported("nsolve: arithmetic of Python's complex"),
        },
    }
}

fn neg(a: &N) -> N {
    match a {
        N::Int(i) => N::Int(-i),
        N::Complex(re, im) => N::Complex(-re, -im),
        N::Val(v) => N::Val(ctx::neg(v)),
    }
}

fn div(a: &N, b: &N) -> N {
    match (a, b) {
        (N::Int(n), N::Val(x)) => N::Val(ok(ctx::rdiv_int(n, x))),
        (N::Val(_), _) | (_, N::Val(_)) => N::Val(ok(ctx::div(&a.value(), &b.value()))),
        // (a float, from code with a quotient that is not evaluated)
        (N::Int(a), N::Int(b)) if !b.is_zero() && a.as_i64().is_some() && b.as_i64().is_some() => {
            let quotient = Rational::new(a.clone(), b.clone()).expect("not 0");
            N::Val(ok(ctx::convert(&Num::Float(quotient.to_f64()))))
        }
        _ => not_ported("nsolve: division of Python numbers"),
    }
}

fn pow(a: &N, b: &N) -> N {
    match (a, b) {
        (N::Val(x), N::Int(n)) => N::Val(ok(ctx::pow_int(x, n))),
        (N::Int(x), N::Int(n)) if let Some(n) = n.as_u64() => N::Int(x.pow(n)),
        (N::Val(_), _) | (_, N::Val(_)) => N::Val(ok(ctx::pow(&a.value(), &b.value()))),
        _ => not_ported("nsolve: powers of Python numbers"),
    }
}

/// `mpmath.mpf(n)`
fn mpf(n: Int) -> N {
    N::Val(Value::Mpf(ok(ctx::mpf(&Num::Int(n)))))
}

/// The value of the code that `lambdify` makes of `e`, in which rounding
/// follows the order that the terms and factors are printed in.
fn eval(e: &Expr, vars: &[Expr], x: &[Value]) -> N {
    let ev = |e: &Expr| eval(e, vars, x);
    if let Some(i) = vars.iter().position(|v| v == e) {
        return N::Val(x[i].clone());
    }
    if let Some(i) = e.as_int() {
        return N::Int(i.clone());
    }
    if e.is_Rational() {
        return div(&mpf(e.p().clone()), &mpf(e.q().clone()));
    }
    if let Some((m, _)) = e.as_float() {
        // (mpf rounds it to the working precision)
        return N::Val(ctx::pos(&Value::Mpf(m.clone())));
    }
    let constant = |c: CtxConstant| N::Val(c.value());
    match e.cls() {
        C::Pi => constant(CtxConstant::Pi),
        C::Exp1 => constant(CtxConstant::E),
        C::GoldenRatio => constant(CtxConstant::Phi),
        C::EulerGamma | C::Catalan => {
            let (prec, rnd) = (ctx::prec(), rsympy_mpf::Rnd::Nearest);
            N::Val(Value::Mpf(match e.cls() {
                C::Catalan => rsympy_mpf::mpf_catalan(prec, rnd),
                _ => rsympy_mpf::mpf_euler(prec, rnd),
            }))
        }
        C::Mod => match (ev(e.arg(0)).value(), ev(e.arg(1)).value()) {
            (Value::Mpf(a), Value::Mpf(b)) => {
                let (prec, rnd) = (ctx::prec(), rsympy_mpf::Rnd::Nearest);
                let v = rsympy_mpf::mpf_mod(&a, &b, prec, rnd);
                N::Val(Value::Mpf(ok(v.map_err(Into::into))))
            }
            _ => raise(TypeError, "unsupported operand type(s) for %"),
        },
        C::ImaginaryUnit => N::Complex(0.0, 1.0),
        C::Add => {
            // StrPrinter._print_Add
            let mut terms = as_ordered_terms(e, None).into_iter();
            let first = ev(&terms.next().expect("an Add has terms"));
            terms.fold(first, |sum, t| add(&sum, &ev(&t)))
        }
        C::Mul => eval_mul(e, &ev),
        C::Pow => eval_pow(e, &ev),
        C::Piecewise => {
            for pair in e.args() {
                if eval_cond(pair.arg(1), &ev) {
                    return ev(pair.arg(0));
                }
            }
            raise(TypeError, "unsupported operand type(s): 'NoneType'")
        }
        C::Abs => match ev(e.arg(0)) {
            N::Int(i) => N::Int(i.abs()),
            v => N::Val(ctx::abs(&v.value())),
        },
        C::Integral => eval_integral(e, vars, x),
        C::Sign => N::Val(ok(ctx::sign(&ev(e.arg(0)).value()))),
        // (`log(x, E)`, as LaTeX is read, keeps its base)
        C::Log => {
            let base = e.args().get(1).map(|b| ev(b).value());
            N::Val(ok(ctx::log(&ev(e.arg(0)).value(), base.as_ref())))
        }
        C::Atan2 => N::Val(ok(ctx::atan2(&ev(e.arg(0)).value(), &ev(e.arg(1)).value()))),
        // CodePrinter._rewriteable_functions
        C::Cot => ev(&e.rewrite("tan")),
        C::Csc => ev(&e.rewrite("sin")),
        C::Sec => ev(&e.rewrite("cos")),
        C::Acot => ev(&e.rewrite("atan")),
        C::Acsc => ev(&e.rewrite("asin")),
        C::Asec => ev(&e.rewrite("acos")),
        C::Coth | C::Csch | C::Sech => ev(&e.rewrite("exp")),
        C::Binomial => ev(&e.rewrite("gamma")),
        C::Sinc => ev(&e.rewrite("sin")),
        C::Heaviside => ev(&e.rewrite("Piecewise")),
        C::Acoth | C::Acsch | C::Asech => ev(&e.rewrite("log")),
        C::Max | C::Min => {
            // (Python's: the first of the greatest ones, as it is)
            let mut items = e.args().iter().map(ev);
            let first = items.next().expect("Max has arguments");
            items.fold(first, |best, x| {
                let (a, b) = (x.value(), best.value());
                let better = if e.is_cls(C::Max) {
                    ctx::gt(&a, &b)
                } else {
                    ctx::lt(&a, &b)
                };
                if ok(better) { x } else { best }
            })
        }
        C::And | C::Or | C::Not => N::Int(Int::from(i64::from(eval_cond(e, &ev)))),
        _ if e.is_a(Tag::Relational) || e.is_a(Tag::BooleanAtom) => {
            N::Int(Int::from(i64::from(eval_cond(e, &ev))))
        }
        // (a Symbol that is no argument stands for itself, and mpmath's
        // matrix takes no Symbols)
        C::Symbol | C::Dummy => raise(TypeError, format!("cannot create mpf from {e}")),
        cls => {
            if let Some(v) = eval_special(e, &ev) {
                return v;
            }
            let f = match cls {
                C::Exp => Builtin::Exp,
                C::Sin => Builtin::Sin,
                C::Cos => Builtin::Cos,
                C::Tan => Builtin::Tan,
                C::Sinh => Builtin::Sinh,
                C::Cosh => Builtin::Cosh,
                C::Tanh => Builtin::Tanh,
                C::Asin => Builtin::Asin,
                C::Acos => Builtin::Acos,
                C::Atan => Builtin::Atan,
                C::Asinh => Builtin::Asinh,
                C::Acosh => Builtin::Acosh,
                C::Atanh => Builtin::Atanh,
                C::Floor => Builtin::Floor,
                C::Frac => Builtin::Frac,
                C::Ceiling => Builtin::Ceil,
                C::Gamma => Builtin::Gamma,
                C::Loggamma => Builtin::Loggamma,
                C::Factorial => Builtin::Factorial,
                _ => not_ported(format!("lambdify of a {}", e.class_name())),
            };
            N::Val(ok(ctx::builtin(f, &ev(e.arg(0)).value())))
        }
    }
}

/// `CodePrinter._print_Derivative` refuses every Derivative but that of a
/// function it has a method for, at the time the function is made.
fn no_derivative(e: &Expr) {
    if e.is_cls(C::Derivative) {
        let obj = e.arg(0);
        if !obj.args().iter().all(Expr::is_Symbol) {
            raise(
                ValueError,
                "MpmathPrinter._print_Derivative(...) only supports functions with symbols as \
                 arguments.",
            );
        } else if obj.is_cls(C::Zeta) {
            not_ported("lambdify of a derivative of zeta");
        }
        raise(
            ErrorKind::PrintMethodNotImplementedError,
            format!(
                "Printer has no method: _print_Derivative_{}",
                obj.class_name()
            ),
        );
    }
    e.args().iter().for_each(no_derivative);
}

/// The functions that mpmath's module has under SymPy's name, or under the
/// one in `lambdify.MPMATH_TRANSLATIONS`.
fn eval_special(e: &Expr, ev: &dyn Fn(&Expr) -> N) -> Option<N> {
    use rsympy_mpf::{ctx_bessel, ctx_elliptic, ctx_expint, ctx_gamma, ctx_hyper, ctx_zeta};
    let args: Vec<pynum::N> = e
        .args()
        .iter()
        .map(|a| match ev(a) {
            N::Int(i) => pynum::N::I(i),
            N::Complex(re, im) => pynum::N::C(re, im),
            N::Val(v) => pynum::N::V(v),
        })
        .collect();
    let one = |f: fn(&pynum::N) -> pynum::N| f(&args[0]);
    let two = |f: fn(&pynum::N, &pynum::N) -> pynum::N| f(&args[0], &args[1]);
    let n = args.len();
    let first = |f: fn(&Value) -> Value| pynum::N::V(f(&args[0].value()));
    let v = pynum::attempt(|| {
        Some(match (e.cls(), n) {
            (C::Re, 1) => first(ctx::re),
            (C::Im, 1) => first(ctx::im),
            (C::Conjugate, 1) => first(ctx::conj),
            (C::Arg, 1) => pynum::N::V(pynum::ok(ctx::arg(&args[0].value()))),
            (C::Erf, 1) => one(ctx_expint::erf),
            (C::Erfc, 1) => one(ctx_expint::erfc),
            (C::Erfi, 1) => one(ctx_expint::erfi),
            (C::Erfinv, 1) => one(ctx_expint::erfinv),
            (C::LambertW, 1 | 2) => {
                let branch = if n == 2 {
                    args[1].value()
                } else {
                    ctx::convert_int(&Int::ZERO)
                };
                pynum::N::V(pynum::ok(ctx_gamma::lambertw(&args[0].value(), &branch)))
            }
            (C::Besselj, 2) => ctx_bessel::besselj(&args[0], &args[1], 0),
            (C::Bessely, 2) => ctx_bessel::bessely(&args[0], &args[1], 0),
            (C::Besseli, 2) => two(ctx_bessel::besseli),
            (C::Besselk, 2) => two(ctx_bessel::besselk),
            (C::Airyai, 1) => ctx_bessel::airyai(&args[0], 0),
            (C::Airybi, 1) => ctx_bessel::airybi(&args[0], 0),
            (C::Polygamma, 2) => {
                let pynum::N::I(m) = &args[0] else {
                    return None;
                };
                pynum::psi(m.as_i64()?, &args[1])
            }
            (C::Zeta, 1) => ctx_zeta::zeta(&args[0], &pynum::N::from(1), 0),
            (C::Zeta, 2) => ctx_zeta::zeta(&args[0], &args[1], 0),
            (C::Harmonic, 1) => one(ctx_zeta::harmonic),
            (C::Polylog, 2) => two(ctx_zeta::polylog),
            (C::Ei, 1) => one(ctx_expint::ei),
            (C::Si, 1) => one(ctx_expint::si),
            (C::Ci, 1) => one(ctx_expint::ci),
            (C::Shi, 1) => one(ctx_expint::shi),
            (C::Chi, 1) => one(ctx_expint::chi),
            (C::Li, 1) => ctx_expint::li(&args[0], false),
            (C::Expint, 2) => two(ctx_expint::expint),
            (C::Fresnels, 1) => one(ctx_expint::fresnels),
            (C::Fresnelc, 1) => one(ctx_expint::fresnelc),
            (C::Beta, 2) => two(ctx_hyper::beta),
            (C::EllipticK, 1) => one(ctx_elliptic::ellipk),
            (C::EllipticE, 1) => one(ctx_elliptic::ellipe),
            (C::EllipticE, 2) => two(ctx_elliptic::ellipe_incomplete),
            (C::EllipticF, 2) => two(ctx_elliptic::ellipf),
            _ => return None,
        })
    });
    ok(v).map(|v| N::Val(v.value()))
}

/// `MpmathPrinter._print_Integral`: `mpmath.quad` of a lambda.
fn eval_integral(e: &Expr, vars: &[Expr], x: &[Value]) -> N {
    let limits = &e.args()[1..];
    if limits.iter().any(|l| l.args().len() != 3) {
        crate::solvers::single::no_method("Only definite integrals are supported");
    }
    let [limit] = limits else {
        not_ported("lambdify of a multiple Integral");
    };
    let bound = |i: usize| pynum::N::from(eval(limit.arg(i), vars, x).value());
    let points = [bound(1), bound(2)];
    let inner: Vec<Expr> = [vec![limit.arg(0).clone()], vars.to_vec()].concat();
    let f = |t: &pynum::N| {
        let values = [vec![t.value()], x.to_vec()].concat();
        pynum::N::from(eval(e.arg(0), &inner, &values).value())
    };
    let v = pynum::attempt(|| rsympy_mpf::ctx_quad::quad(&f, &points));
    N::Val(ok(v).value())
}

/// `CodePrinter._print_Mul`
fn eval_mul(e: &Expr, ev: &dyn Fn(&Expr) -> N) -> N {
    let (c, rest) = e.as_coeff_Mul(false);
    let negative = ops::lt(&c, &Expr::integer(0)).truthy();
    let expr = if negative {
        keep_coeff(&-&c, &rest, false, false)
    } else {
        e.clone()
    };

    let mut a = Vec::new(); // items in the numerator
    let mut b = Vec::new(); // items that are in the denominator (if any)
    // Gather args for numerator/denominator
    for item in as_ordered_factors(&expr, None) {
        if item.is_commutative() == Some(true)
            && item.is_Pow()
            && item.arg(1).is_Rational()
            && item.arg(1).is_negative() == Some(true)
        {
            let exp = -item.arg(1);
            if exp.is_cls(C::One) {
                b.push(item.arg(0).clone());
            } else {
                b.push(pow_with(item.arg(0), &exp, false));
            }
        } else {
            a.push(item);
        }
    }
    let product = |v: &[Expr]| {
        v[1..]
            .iter()
            .fold(ev(&v[0]), |product, item| mul(&product, &ev(item)))
    };
    // (the sign is the first factor's; what is rounded is the same)
    let mut num = if a.is_empty() {
        N::Int(Int::ONE)
    } else {
        product(&a)
    };
    if negative {
        num = neg(&num);
    }
    if b.is_empty() {
        num
    } else {
        div(&num, &product(&b))
    }
}

/// `_hprint_Pow`
fn eval_pow(e: &Expr, ev: &dyn Fn(&Expr) -> N) -> N {
    let (base, exp) = (e.arg(0), e.arg(1));
    let sqrt = |b: &Expr| N::Val(ok(ctx::builtin(Builtin::Sqrt, &ev(b).value())));
    let one = N::Int(Int::ONE);
    if exp.is_cls(C::Half) {
        return sqrt(base);
    }
    if e.is_commutative() == Some(true) {
        if (-exp).is_cls(C::Half) {
            return div(&one, &sqrt(base));
        }
        if exp.is_cls(C::NegativeOne) {
            return div(&one, &ev(base));
        }
    }
    pow(&ev(base), &ev(exp))
}

/// The value of a condition.
fn eval_cond(c: &Expr, ev: &dyn Fn(&Expr) -> N) -> bool {
    match c.cls() {
        C::BooleanTrue => true,
        C::BooleanFalse => false,
        C::And => c.args().iter().all(|a| eval_cond(a, ev)),
        C::Or => c.args().iter().any(|a| eval_cond(a, ev)),
        C::Not => !eval_cond(c.arg(0), ev),
        _ if c.is_a(Tag::Relational) => {
            let (a, b) = (ev(c.arg(0)).value(), ev(c.arg(1)).value());
            match c.cls() {
                C::Equality => ctx::eq(&a, &b),
                C::Unequality => !ctx::eq(&a, &b),
                C::StrictLessThan => ok(ctx::lt(&a, &b)),
                C::LessThan => ok(ctx::le(&a, &b)),
                C::StrictGreaterThan => ok(ctx::gt(&a, &b)),
                C::GreaterThan => ok(ctx::ge(&a, &b)),
                _ => not_ported("lambdify of this Relational"),
            }
        }
        _ => not_ported(format!("lambdify of a {}", c.class_name())),
    }
}

// ---------------------------------------------------------------------------
// mpmath.findroot

type Function<'a> = &'a dyn Fn(&[Value]) -> Vec<Value>;
type Jacobian<'a> = &'a dyn Fn(&[Value]) -> Vec<Vec<Value>>;
/// Takes the pairs that a solver generates (the next approximation and its
/// error); true to stop.
type Sink<'a> = &'a mut dyn FnMut(Vec<Value>, Value) -> bool;

fn float(x: f64) -> Value {
    ok(ctx::convert(&Num::Float(x)))
}

fn is_zero(x: &Value) -> bool {
    !ctx::truthy(x)
}

/// `mp.convert(x)`
fn convert(x: &Obj) -> Value {
    let num = match x {
        Obj::Int(i) => Num::Int(i.clone()),
        Obj::Bool(b) => Num::Int(Int::from(i64::from(*b))),
        Obj::Float(x) => Num::Float(*x),
        Obj::Complex(re, im) => Num::Complex(*re, *im),
        Obj::Str(s) => Num::Str(s.to_string()),
        Obj::Expr(e) => {
            if let Some((m, _)) = e.as_float() {
                return Value::Mpf(m.clone());
            } else if e.is_Rational() {
                return Value::Mpf(as_mpf_val(e, ctx::prec()));
            }
            // Add._mpc_, Mul._mpc_ and ImaginaryUnit._mpc_
            let (re, rest) = e.as_coeff_Add(false);
            let (im, unit) = rest.as_coeff_Mul(false);
            if unit.is_cls(C::ImaginaryUnit) && re.is_Number() && im.is_Number() {
                return Value::Mpc((as_mpf_val(&re, 53), as_mpf_val(&im, 53)));
            }
            raise(TypeError, format!("cannot create mpf from {e}"))
        }
        _ => not_ported("nsolve: this starting point"),
    };
    ok(ctx::convert(&num))
}

/// `norm(x)`: `abs`, or the max-norm.
fn norm(x: &[Value]) -> Value {
    let mut best = ctx::abs(&x[0]);
    for v in &x[1..] {
        let v = ctx::abs(v);
        if ok(ctx::gt(&v, &best)) {
            best = v;
        }
    }
    best
}

/// `mpmath.findroot(f, x0, solver, tol, verify, maxsteps, J=j)`. With `j`
/// the function is multidimensional.
fn findroot(f: Function, j: Option<Jacobian>, args: &NsolveArgs) -> Vec<Value> {
    ctx::extraprec(20, || {
        // initialize arguments
        let tol = match &args.tol {
            None => ok(ctx::ldexp(&CtxConstant::Eps.value(), 10)),
            Some(tol) => ok(ctx::convert(tol)),
        };
        let x0: Vec<Value> = match &args.x0 {
            X0::One(x) => vec![convert(x)],
            X0::Many(v) => v.iter().map(convert).collect(),
        };
        let solver = args.solver.as_deref().unwrap_or("secant");
        const SOLVERS: [&str; 12] = [
            "newton", "secant", "mnewton", "halley", "muller", "bisect", "illinois", "pegasus",
            "anderson", "ridder", "anewton", "mdnewton",
        ];
        if !SOLVERS.contains(&solver) {
            raise(ValueError, "could not recognize solver");
        }

        let fx = match j {
            None => {
                let Some(first) = x0.first() else {
                    raise(ErrorKind::IndexError, "list index out of range")
                };
                f(std::slice::from_ref(first))
            }
            Some(_) => f(&x0),
        };
        // happily return starting point if it's a root
        if is_zero(&norm(&fx)) {
            return if j.is_some() { x0 } else { x0[..1].to_vec() };
        }

        // use solver
        let mut last: Option<Vec<Value>> = None;
        let mut i = 0;
        let mut run = |maxsteps: usize, solve: &dyn Fn(Sink)| {
            let maxsteps = args.maxsteps.unwrap_or(maxsteps);
            solve(&mut |x, error| {
                i += 1;
                let size = norm(&x);
                let scale = if ok(ctx::gt(&size, &ctx::one())) {
                    size
                } else {
                    ctx::one()
                };
                let done = ok(ctx::lt(&error, &ctx::mul(&tol, &scale))) || i >= maxsteps;
                last = Some(x);
                done
            });
        };
        let f1 = |x: &Value| f(std::slice::from_ref(x)).remove(0);
        match (j, solver) {
            // only one multidimensional solver available at the moment
            (Some(j), _) => run(10, &|sink| mdnewton(f, j, &x0, sink)),
            (None, "secant") => {
                let [a, b] = starting_points(&x0);
                run(30, &|sink| secant(&f1, &a, &b, sink));
            }
            (None, "muller") => {
                let points = starting_points::<3>(&x0);
                run(30, &|sink| muller(&f1, &points, sink));
            }
            (None, "bisect") => {
                let (a, b) = interval(&x0);
                run(100, &|sink| bisect(&f1, a, b, sink));
            }
            (None, "illinois" | "pegasus" | "anderson") => {
                let (a, b) = interval(&x0);
                run(30, &|sink| illinois(&f1, solver, a, b, &tol, sink));
            }
            (None, "ridder") => {
                let (a, b) = interval(&x0);
                run(30, &|sink| ridder(&f1, a, b, &tol, sink));
            }
            (None, "newton" | "mnewton" | "halley" | "anewton") => {
                let [x] = x0.as_slice() else {
                    raise(
                        ValueError,
                        format!("expected 1 starting point, got {}", x0.len()),
                    )
                };
                let solve = match solver {
                    "newton" => newton,
                    "mnewton" => mnewton,
                    "halley" => halley,
                    _ => anewton,
                };
                run(20, &|sink| solve(&f1, x, sink));
            }
            _ => not_ported(format!("findroot with solver='{solver}'")),
        }
        let Some(x) = last else {
            raise(
                ValueError,
                "Could not find root using the given solver.\n\
                 Try another starting point or tweak arguments.",
            )
        };
        if args.verify {
            // TODO: better condition?
            let size = ok(ctx::pow_int(&norm(&f(&x)), &Int::from(2)));
            if ok(ctx::gt(&size, &tol)) {
                raise(
                    ValueError,
                    "Could not find root within given tolerance.\n\
                     Try another starting point or tweak arguments.",
                );
            }
        }
        x
    })
}

/// Up to K starting points; those not given are 0.25 from the one before.
fn starting_points<const K: usize>(x0: &[Value]) -> [Value; K] {
    if x0.is_empty() || x0.len() > K {
        raise(
            ValueError,
            format!("expected 1 to {K} starting points, got {}", x0.len()),
        );
    }
    let mut points = x0.to_vec();
    while points.len() < K {
        points.push(ctx::add(&points[points.len() - 1], &float(0.25)));
    }
    points.try_into().expect("K points")
}

/// The two ends of an interval.
fn interval(x0: &[Value]) -> (&Value, &Value) {
    match x0 {
        [a, b] => (a, b),
        _ => raise(
            ValueError,
            format!("expected interval of 2 points, got {}", x0.len()),
        ),
    }
}

/// `mpmath.diff(f, x)`: by a step of 2^-(prec + 10) to both sides.
fn diff(f: &dyn Fn(&Value) -> Value, x: &Value) -> Value {
    let prec = ctx::prec();
    // hsteps
    let v = ctx::workprec((prec + 20) * 2, || {
        let h = ok(ctx::ldexp(&ctx::one(), -prec - 10));
        let [a, b] = [-1, 1].map(|k| f(&ctx::add(x, &ctx::mul_int(&h, &Int::from(k)))));
        // difference
        let d = ctx::add(&float(0.0), &ctx::mul_int(&a, &Int::from(-1)));
        ok(ctx::div(
            &ctx::add(&d, &b),
            &ctx::mul_int(&h, &Int::from(2)),
        ))
    });
    ctx::pos(&v)
}

/// `Newton`
fn newton(f: &dyn Fn(&Value) -> Value, x0: &Value, sink: Sink) {
    let mut x0 = x0.clone();
    loop {
        let x1 = ctx::sub(&x0, &ok(ctx::div(&f(&x0), &diff(f, &x0))));
        let error = ctx::abs(&ctx::sub(&x1, &x0));
        x0 = x1;
        if sink(vec![x0.clone()], error) {
            break;
        }
    }
}

/// `MNewton`
fn mnewton(f: &dyn Fn(&Value) -> Value, x0: &Value, sink: Sink) {
    let mut x = x0.clone();
    let df = |x: &Value| diff(f, x);
    loop {
        let fx = f(&x);
        if is_zero(&fx) {
            break;
        }
        let dfx = df(&x);
        let d2fx = diff(&df, &x);
        // x = x - F(x)/F'(x) with F(x) = f(x)/f'(x)
        let slope = ctx::sub(&dfx, &ok(ctx::div(&ctx::mul(&fx, &d2fx), &dfx)));
        let next = ctx::sub(&x, &ok(ctx::div(&fx, &slope)));
        let error = ctx::abs(&ctx::sub(&next, &x));
        x = next;
        if sink(vec![x.clone()], error) {
            break;
        }
    }
}

/// `Halley`
fn halley(f: &dyn Fn(&Value) -> Value, x0: &Value, sink: Sink) {
    let mut x = x0.clone();
    let df = |x: &Value| diff(f, x);
    let two = Int::from(2);
    loop {
        let fx = f(&x);
        let dfx = df(&x);
        let d2fx = diff(&df, &x);
        let below = ctx::sub(
            &ctx::mul_int(&ok(ctx::pow_int(&dfx, &two)), &two),
            &ctx::mul(&fx, &d2fx),
        );
        let step = ok(ctx::div(&ctx::mul(&ctx::mul_int(&fx, &two), &dfx), &below));
        let next = ctx::sub(&x, &step);
        let error = ctx::abs(&ctx::sub(&next, &x));
        x = next;
        if sink(vec![x.clone()], error) {
            break;
        }
    }
}

/// `ANewton`
fn anewton(f: &dyn Fn(&Value) -> Value, x0: &Value, sink: Sink) {
    /// `phi`, to which `steffensen` was applied so many times.
    fn phi(f: &dyn Fn(&Value) -> Value, times: usize, x: &Value) -> Value {
        if times == 0 {
            return ctx::sub(x, &ok(ctx::div(&f(x), &diff(f, x))));
        }
        let fx = phi(f, times - 1, x);
        let ffx = phi(f, times - 1, &fx);
        let two = Int::from(2);
        let above = ctx::sub(&ctx::mul(x, &ffx), &ok(ctx::pow_int(&fx, &two)));
        let below = ctx::add(&ctx::sub(&ffx, &ctx::mul_int(&fx, &two)), x);
        ok(ctx::div(&above, &below))
    }
    let mut x0 = x0.clone();
    let mut error = float(0.0);
    let mut counter = 0;
    let mut times = 0;
    loop {
        let Some(next) = catch_kind(ZeroDivisionError, || phi(f, times, &x0)) else {
            break;
        };
        let before = std::mem::replace(&mut error, ctx::abs(&ctx::sub(&x0, &next)));
        x0 = next;
        // TODO: decide not to use convergence acceleration
        if !is_zero(&error) {
            let change = ctx::abs(&ctx::sub(&error, &before));
            if ok(ctx::lt(&ok(ctx::div(&change, &error)), &ctx::one())) {
                counter += 1;
            }
        }
        if counter >= 3 {
            // accelerate convergence
            times += 1;
            counter = 0;
        }
        if sink(vec![x0.clone()], error.clone()) {
            break;
        }
    }
}

/// `Secant`
fn secant(f: &dyn Fn(&Value) -> Value, x0: &Value, x1: &Value, sink: Sink) {
    let (mut x0, mut x1) = (x0.clone(), x1.clone());
    let mut f0 = f(&x0);
    loop {
        let f1 = f(&x1);
        let l = ctx::sub(&x1, &x0);
        if is_zero(&l) {
            break;
        }
        let s = ok(ctx::div(&ctx::sub(&f1, &f0), &l));
        if is_zero(&s) {
            break;
        }
        let next = ctx::sub(&x1, &ok(ctx::div(&f1, &s)));
        x0 = std::mem::replace(&mut x1, next);
        f0 = f1;
        if sink(vec![x1.clone()], ctx::abs(&l)) {
            break;
        }
    }
}

/// `Muller`
fn muller(f: &dyn Fn(&Value) -> Value, points: &[Value; 3], sink: Sink) {
    let [mut x0, mut x1, mut x2] = points.clone();
    let (mut fx0, mut fx1, mut fx2) = (f(&x0), f(&x1), f(&x2));
    let slope = |fa: &Value, fb: &Value, a: &Value, b: &Value| {
        ok(ctx::div(&ctx::sub(fa, fb), &ctx::sub(a, b)))
    };
    loop {
        let fx2x1 = slope(&fx1, &fx2, &x1, &x2);
        let fx2x0 = slope(&fx0, &fx2, &x0, &x2);
        let fx1x0 = slope(&fx0, &fx1, &x0, &x1);
        let w = ctx::sub(&ctx::add(&fx2x1, &fx2x0), &fx1x0);
        let fx2x1x0 = slope(&fx1x0, &fx2x1, &x0, &x2);
        if is_zero(&w) && is_zero(&fx2x1x0) {
            break;
        }
        x0 = x1;
        fx0 = fx1;
        x1 = x2;
        fx1 = fx2.clone();
        // denominator should be as large as possible => choose sign
        let square = ok(ctx::pow_int(&w, &Int::from(2)));
        let product = ctx::mul(&ctx::mul_int(&fx2, &Int::from(4)), &fx2x1x0);
        let mut r = ok(ctx::builtin(Builtin::Sqrt, &ctx::sub(&square, &product)));
        if ok(ctx::gt(
            &ctx::abs(&ctx::sub(&w, &r)),
            &ctx::abs(&ctx::add(&w, &r)),
        )) {
            r = ctx::neg(&r);
        }
        let step = ok(ctx::div(
            &ctx::mul_int(&fx2, &Int::from(2)),
            &ctx::add(&w, &r),
        ));
        x2 = ctx::sub(&x1, &step);
        fx2 = f(&x2);
        if sink(vec![x2.clone()], ctx::abs(&ctx::sub(&x2, &x1))) {
            break;
        }
    }
}

/// `(a + b)/2`
fn middle(a: &Value, b: &Value) -> Value {
    ok(ctx::div(&ctx::add(a, b), &float(2.0)))
}

/// `Bisection`
fn bisect(f: &dyn Fn(&Value) -> Value, a: &Value, b: &Value, sink: Sink) {
    let zero = float(0.0);
    let (mut a, mut b) = (a.clone(), b.clone());
    let mut l = ctx::sub(&b, &a);
    let mut fb = f(&b);
    loop {
        let m = ok(ctx::ldexp(&ctx::add(&a, &b), -1));
        let fm = f(&m);
        let sign = ctx::mul(&fm, &fb);
        if ok(ctx::lt(&sign, &zero)) {
            a = m;
        } else if ok(ctx::gt(&sign, &zero)) {
            b = m;
            fb = fm;
        } else if sink(vec![m], zero.clone()) {
            break;
        }
        l = ok(ctx::div(&l, &float(2.0)));
        if sink(vec![middle(&a, &b)], ctx::abs(&l)) {
            break;
        }
    }
}

/// `Illinois`, `Pegasus` and `Anderson`
fn illinois(
    f: &dyn Fn(&Value) -> Value,
    method: &str,
    a: &Value,
    b: &Value,
    tol: &Value,
    sink: Sink,
) {
    let zero = float(0.0);
    let (mut a, mut b) = (a.clone(), b.clone());
    let (mut fa, mut fb) = (f(&a), f(&b));
    loop {
        let l = ctx::sub(&b, &a);
        if is_zero(&l) {
            break;
        }
        let s = ok(ctx::div(&ctx::sub(&fb, &fa), &l));
        let z = ctx::sub(&a, &ok(ctx::div(&fa, &s)));
        let fz = f(&z);
        if ok(ctx::lt(&ctx::abs(&fz), tol)) {
            sink(vec![z], l);
            break;
        }
        if ok(ctx::lt(&ctx::mul(&fz, &fb), &zero)) {
            // root in [z, b]
            a = b;
            fa = fb;
        } else {
            // root in [a, z]
            let m = match method {
                "pegasus" => ok(ctx::div(&fb, &ctx::add(&fb, &fz))),
                "anderson" => {
                    let m = ctx::sub(&ctx::one(), &ok(ctx::div(&fz, &fb)));
                    if ok(ctx::gt(&m, &zero)) {
                        m
                    } else {
                        float(0.5)
                    }
                }
                _ => float(0.5),
            };
            fa = ctx::mul(&m, &fa); // scale down to ensure convergence
        }
        b = z;
        fb = fz;
        if sink(vec![middle(&a, &b)], ctx::abs(&l)) {
            break;
        }
    }
}

/// `Ridder`
fn ridder(f: &dyn Fn(&Value) -> Value, x1: &Value, x2: &Value, tol: &Value, sink: Sink) {
    let zero = float(0.0);
    let (mut x1, mut x2) = (x1.clone(), x2.clone());
    let (mut fx1, mut fx2) = (f(&x1), f(&x2));
    loop {
        let x3 = ctx::mul(&float(0.5), &ctx::add(&x1, &x2));
        let fx3 = f(&x3);
        let root = ctx::sub(
            &ok(ctx::pow_int(&fx3, &Int::from(2))),
            &ctx::mul(&fx1, &fx2),
        );
        let step = ctx::mul(
            &ctx::mul(&ctx::sub(&x3, &x1), &ok(ctx::sign(&ctx::sub(&fx1, &fx2)))),
            &fx3,
        );
        let step = ok(ctx::div(&step, &ok(ctx::builtin(Builtin::Sqrt, &root))));
        let x4 = ctx::add(&x3, &step);
        let fx4 = f(&x4);
        if ok(ctx::lt(&ctx::abs(&fx4), tol)) {
            sink(vec![x4], ctx::abs(&ctx::sub(&x1, &x2)));
            break;
        }
        if ok(ctx::lt(&ctx::mul(&fx4, &fx2), &zero)) {
            // root in [x4, x2]
            x1 = x4;
            fx1 = fx4;
        } else {
            // root in [x1, x4]
            x2 = x4;
            fx2 = fx4;
        }
        let error = ctx::abs(&ctx::sub(&x1, &x2));
        if sink(vec![middle(&x1, &x2)], error) {
            break;
        }
    }
}

/// `MDNewton`
fn mdnewton(f: Function, j: Jacobian, x0: &[Value], sink: Sink) {
    let mut x0 = x0.to_vec();
    let mut fx = f(&x0);
    let mut fxnorm = norm(&fx);
    let mut cancel = false;
    while !cancel {
        // get direction of descent
        let fxn: Vec<Value> = fx.iter().map(ctx::neg).collect();
        let s = lu_solve(j(&x0), fxn);
        // damping step size TODO: better strategy (hard task)
        let mut l = ctx::one();
        let mut x1: Vec<Value> = x0.iter().zip(&s).map(|(x, s)| ctx::add(x, s)).collect();
        loop {
            if x1.iter().zip(&x0).all(|(a, b)| ctx::eq(a, b)) {
                cancel = true; // canceled, won't get more excact
                break;
            }
            fx = f(&x1);
            let newnorm = norm(&fx);
            if ok(ctx::lt(&newnorm, &fxnorm)) {
                // new x accepted
                fxnorm = newnorm;
                x0 = x1;
                break;
            }
            l = ok(ctx::div(&l, &float(2.0)));
            x1 = x0
                .iter()
                .zip(&s)
                .map(|(x, s)| ctx::add(x, &ctx::mul(&l, s)))
                .collect();
        }
        if sink(x0.clone(), fxnorm.clone()) {
            break;
        }
    }
}

/// `ctx.fsum(abs(x) for x in xs)`
fn sum_abs<'a>(xs: impl Iterator<Item = &'a Value>) -> Value {
    let terms: Vec<_> = xs
        .map(|x| match ctx::abs(x) {
            Value::Mpf(x) => x,
            Value::Mpc(_) => unreachable!("abs is real"),
        })
        .collect();
    Value::Mpf(rsympy_mpf::mpf_sum(
        &terms,
        ctx::prec(),
        ctx::rounding(),
        false,
    ))
}

/// `mpmath.lu_solve(A, b)`
fn lu_solve(mut a: Vec<Vec<Value>>, mut b: Vec<Value>) -> Vec<Value> {
    ctx::extraprec(10, || {
        let n = b.len();
        if a.iter().any(|row| row.len() != n) {
            not_ported("lu_solve for an overdetermined system");
        }
        let singular = || -> ! { raise(ZeroDivisionError, "matrix is numerically singular") };
        // LU_decomp
        // each pivot element has to be bigger
        let mut mnorm = sum_abs(a.iter().map(|row| &row[0]));
        for j in 1..n {
            let column = sum_abs(a.iter().map(|row| &row[j]));
            if ok(ctx::gt(&column, &mnorm)) {
                mnorm = column;
            }
        }
        let tol = ctx::abs(&ctx::mul(&mnorm, &CtxConstant::Eps.value()));
        for j in 0..n - 1 {
            // pivoting, choose max(abs(reciprocal row sum)*abs(pivot element))
            let mut biggest = float(0.0);
            let mut p = None;
            for (k, row) in a.iter().enumerate().skip(j) {
                let s = sum_abs(row[j..].iter());
                if ok(ctx::le(&ctx::abs(&s), &tol)) {
                    singular();
                }
                let current = ctx::mul(&ok(ctx::rdiv_int(&Int::ONE, &s)), &ctx::abs(&row[j]));
                if ok(ctx::gt(&current, &biggest)) {
                    biggest = current;
                    p = Some(k);
                }
            }
            let Some(p) = p else {
                raise(TypeError, "invalid index")
            };
            // swap rows according to p
            a.swap(j, p);
            b.swap(j, p);
            if ok(ctx::le(&ctx::abs(&a[j][j]), &tol)) {
                singular();
            }
            // calculate elimination factors and add rows
            for i in j + 1..n {
                a[i][j] = ok(ctx::div(&a[i][j], &a[j][j]));
                for k in j + 1..n {
                    a[i][k] = ctx::sub(&a[i][k], &ctx::mul(&a[i][j], &a[j][k]));
                }
            }
        }
        if ok(ctx::le(&ctx::abs(&a[n - 1][n - 1]), &tol)) {
            singular();
        }
        // L_solve
        for i in 1..n {
            for j in 0..i {
                b[i] = ctx::sub(&b[i], &ctx::mul(&a[i][j], &b[j]));
            }
        }
        // U_solve
        for i in (0..n).rev() {
            for j in i + 1..n {
                b[i] = ctx::sub(&b[i], &ctx::mul(&a[i][j], &b[j]));
            }
            b[i] = ok(ctx::div(&b[i], &a[i][i]));
        }
        b
    })
}
