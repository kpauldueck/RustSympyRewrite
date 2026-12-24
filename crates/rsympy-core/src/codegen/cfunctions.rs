//! `sympy.codegen.cfunctions`: the math functions of the C standard
//! library (`expm1`, `log1p`, `exp2`, `log2`, `fma`, `log10`, `Sqrt`,
//! `Cbrt`, `hypot`), and `isnan` and `isinf`.

use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::facts::Fact;
use crate::functions::exponential::argument_index_error;
use crate::functions::{
    Head, Hints, application, call, default_eval_evalf, default_eval_is, exp, head as class_head,
    log, misc,
};
use crate::generated::ClassId as C;
use crate::numbers::{float_to_rational, s};
use crate::ops;
use crate::power::pow;

fn int(n: i64) -> Expr {
    Expr::integer(n)
}

/// `x + 1`.
fn plus_one(x: &Expr) -> Expr {
    ops::add(x, &s::one())
}

/// What the function `cls` stands for: SymPy's `_expm1`, `_log1p`,
/// `_exp2`, `_log2`, `_fma`, `_log10`, `_Sqrt`, `_Cbrt` and `_hypot`.
fn meaning(cls: C, args: &[Expr]) -> Expr {
    let x = &args[0];
    let log_base = |b: i64| ops::div(&log(x), &log(&int(b)));
    match cls {
        C::Expm1 => ops::sub(&exp(x), &s::one()),
        C::Log1p => log(&plus_one(x)),
        C::Exp2 => pow(&int(2), x),
        C::Log2 => log_base(2),
        C::Fma => ops::add(&ops::mul(x, &args[1]), &args[2]),
        C::Log10 => log_base(10),
        C::SqrtFunction => pow(x, &s::half()),
        C::CbrtFunction => pow(x, &Expr::rational(1, 3)),
        C::Hypot => {
            let square = |x: &Expr| pow(x, &int(2));
            misc::sqrt(&ops::add(&square(x), &square(&args[1])), None)
        }
        _ => unreachable!("{cls:?} is not in cfunctions"),
    }
}

/// `_eval_expand_func(**hints)` of all of them.
pub(crate) fn expand_func(e: &Expr, _hints: &Hints) -> Expr {
    meaning(e.cls(), e.args())
}

/// `_eval_rewrite_as_exp`, `_eval_rewrite_as_log`, `_eval_rewrite_as_Pow`
/// and `_eval_rewrite_as_tractable`, each written for one argument:
/// `hypot` and `fma` give a `TypeError`.
pub(crate) fn rewrite(e: &Expr, args: &[Expr], _hints: &Hints) -> Option<Expr> {
    if args.len() > 1 {
        super::too_many_arguments("_eval_rewrite_as_Pow");
    }
    Some(meaning(e.cls(), args))
}

/// The head of one of the functions of this module.
pub struct CFunctionHead(C);

static HEADS: [CFunctionHead; 9] = [
    CFunctionHead(C::Expm1),
    CFunctionHead(C::Log1p),
    CFunctionHead(C::Exp2),
    CFunctionHead(C::Log2),
    CFunctionHead(C::Fma),
    CFunctionHead(C::Log10),
    CFunctionHead(C::SqrtFunction),
    CFunctionHead(C::CbrtFunction),
    CFunctionHead(C::Hypot),
];

/// The head of `isnan` or `isinf`.
pub struct TestHead(C);

static TESTS: [TestHead; 2] = [TestHead(C::IsNan), TestHead(C::IsInf)];

/// The head of a class of this module.
pub(super) fn head(cls: C) -> Option<&'static dyn Head> {
    let function = HEADS.iter().find(|h| h.0 == cls);
    function.map(|h| h as &dyn Head).or_else(|| {
        let test = TESTS.iter().find(|h| h.0 == cls);
        test.map(|h| h as &dyn Head)
    })
}

/// `log2.eval(arg)` and `log10.eval(arg)`.
fn log_base_eval(arg: &Expr, base: i64) -> Option<Expr> {
    let base = int(base);
    if arg.is_number() {
        let args = [arg.clone(), base];
        class_head(C::Log).eval(&args).filter(Expr::is_Atom)
    } else if arg.is_Pow() && *arg.arg(0) == base {
        Some(arg.arg(1).clone())
    } else {
        None
    }
}

impl Head for CFunctionHead {
    fn class_id(&self) -> C {
        self.0
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let arg = &args[0];
        let eval = |cls: C, x: Expr| class_head(cls).eval(&[x]);
        match self.0 {
            C::Expm1 => Some(ops::sub(&eval(C::Exp, arg.clone())?, &s::one())),
            C::Log1p => {
                if arg.is_Rational() {
                    Some(log(&plus_one(arg)))
                } else if !arg.is_Float() {
                    // not safe to add 1 to Float
                    eval(C::Log, plus_one(arg))
                } else {
                    Some(log(&plus_one(&float_to_rational(arg))))
                }
            }
            C::Exp2 => arg.is_number().then(|| meaning(C::Exp2, args)),
            C::Log2 => log_base_eval(arg, 2),
            C::Log10 => log_base_eval(arg, 10),
            _ => None,
        }
    }

    fn eval_is(&self, e: &Expr, fact: Fact) -> Option<bool> {
        let x = e.arg(0);
        match (self.0, fact) {
            (C::Expm1, Fact::Real | Fact::Finite) => x.is(fact),
            (C::Log1p, Fact::Real) => plus_one(x).is_nonnegative(),
            (C::Log1p, Fact::Finite) => {
                if plus_one(x).is_zero() == Some(true) {
                    return Some(false);
                }
                x.is_finite()
            }
            (C::Log1p, Fact::Positive | Fact::Zero | Fact::Nonnegative) => x.is(fact),
            _ => default_eval_is(e, fact),
        }
    }

    fn fdiff(&self, e: &Expr, argindex: usize) -> Expr {
        let x = e.arg(0);
        let over_log = |b: i64| ops::div(&s::one(), &ops::mul(&log(&int(b)), x));
        match (self.0, argindex) {
            (C::Expm1, 1) => exp(x),
            (C::Log1p, 1) => ops::div(&s::one(), &plus_one(x)),
            (C::Exp2, 1) => ops::mul(e, &log(&int(2))),
            (C::Log2, 1) => over_log(2),
            (C::Log10, 1) => over_log(10),
            (C::Fma, 1 | 2) => e.arg(2 - argindex).clone(),
            (C::Fma, 3) => s::one(),
            (C::SqrtFunction, 1) => ops::div(&pow(x, &Expr::rational(-1, 2)), &int(2)),
            (C::CbrtFunction, 1) => ops::div(&pow(x, &Expr::rational(-2, 3)), &int(3)),
            (C::Hypot, 1 | 2) => {
                let twice = ops::mul(&int(2), e.arg(argindex - 1));
                let func = call(C::Hypot, e.args().to_vec());
                ops::div(&twice, &ops::mul(&int(2), &func))
            }
            _ => argument_index_error(e, argindex),
        }
    }

    fn eval_evalf(&self, e: &Expr, prec: i64) -> Option<Expr> {
        if self.0 == C::Log2 {
            // (the binary precision, taken as a number of digits)
            return Some(crate::evalf::evalf(&e.rewrite("log"), prec));
        }
        default_eval_evalf(self, e, prec)
    }
}

impl Head for TestHead {
    fn class_id(&self) -> C {
        self.0
    }

    fn new(&self, args: Vec<Expr>, evaluate: Option<bool>) -> Expr {
        application::application_new(self, args, evaluate)
    }

    fn eval(&self, args: &[Expr]) -> Option<Expr> {
        let [arg] = args else {
            raise(ErrorKind::TypeError, "eval() takes 2 positional arguments");
        };
        let holds = if self.0 == C::IsNan {
            if arg.is_cls(C::NaN) {
                Some(true)
            } else {
                arg.is_number().then_some(false)
            }
        } else if arg.is_infinite() == Some(true) {
            Some(true)
        } else {
            (arg.is_finite() == Some(true)).then_some(false)
        };
        holds.map(|b| if b { s::true_() } else { s::false_() })
    }
}
