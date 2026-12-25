//! The `Rule` dataclasses of `sympy.integrals.manualintegrate`: their
//! fields, `eval` and `contains_dont_know`.
//!
//! SymPy has one dataclass for each rule. Here a [`Rule`] is its class (a
//! [`RuleClass`]) and its fields in the dataclass's order, so that
//! equality, attributes and the recorded form need no code for each class.

use std::rc::Rc;

use crate::add::add;
use crate::basic::{Pattern, SubsArgs, subs};
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;
use crate::exprtools::fraction;
use crate::functions::misc::sqrt as sqrt_with;
use crate::functions::piecewise::piecewise;
use crate::functions::{abs, call, cos, exp, log, sin};
use crate::generated::{ClassId as C, Tag};
use crate::matching::ReplaceQuery;
use crate::numbers::{py_eq, s};
use crate::ops;
use crate::relational::{equality, unequality};

use super::deps;
use super::rules::{inverse_trig_rule, sqrt_quadratic_rule};

/// A shared rule, compared by identity where Python uses `is`.
pub type RuleRef = Rc<Rule>;

/// A field of a rule: whatever Python object SymPy stores there.
#[derive(Clone, Debug)]
pub enum Field {
    None,
    /// A Python `int`: SymPy writes some literals without sympifying them.
    Int(i64),
    /// A Python `bool`.
    Bool(bool),
    Expr(Expr),
    /// `list[Expr]`.
    Exprs(Vec<Expr>),
    Rule(RuleRef),
    /// `list[Rule]`.
    Rules(Vec<RuleRef>),
    /// `list[tuple[Rule, bool | Boolean]]`.
    Cases(Vec<(RuleRef, Field)>),
}

impl From<Expr> for Field {
    fn from(e: Expr) -> Field {
        Field::Expr(e)
    }
}

impl From<&Expr> for Field {
    fn from(e: &Expr) -> Field {
        Field::Expr(e.clone())
    }
}

impl From<RuleRef> for Field {
    fn from(r: RuleRef) -> Field {
        Field::Rule(r)
    }
}

impl Field {
    /// The value as a SymPy object (Python's `sympify` of it).
    pub fn expr(&self) -> Expr {
        match self {
            Field::Expr(e) => e.clone(),
            Field::Int(i) => Expr::integer(*i),
            Field::Bool(true) => s::true_(),
            Field::Bool(false) => s::false_(),
            _ => raise(ErrorKind::TypeError, "a rule's field that is no expression"),
        }
    }

    pub fn rule(&self) -> &RuleRef {
        match self {
            Field::Rule(r) => r,
            _ => raise(ErrorKind::AttributeError, "a rule's field that is no rule"),
        }
    }

    fn rules(&self) -> &[RuleRef] {
        match self {
            Field::Rules(r) => r,
            Field::Exprs(v) if v.is_empty() => &[],
            _ => raise(ErrorKind::TypeError, "a rule's field that is no list"),
        }
    }
}

impl PartialEq for Field {
    /// Python's `==`.
    fn eq(&self, other: &Field) -> bool {
        use Field as F;
        match (self, other) {
            (F::None, F::None) => true,
            (F::Exprs(a), F::Exprs(b)) => a == b,
            (F::Rule(a), F::Rule(b)) => a == b,
            (F::Rules(a), F::Rules(b)) => a == b,
            (F::Cases(a), F::Cases(b)) => a == b,
            (F::Int(_) | F::Bool(_) | F::Expr(_), F::Int(_) | F::Bool(_) | F::Expr(_)) => {
                py_eq(&self.expr(), &other.expr())
            }
            _ => false,
        }
    }
}

macro_rules! rule_classes {
    ($($(#[$doc:meta])* $name:ident($($field:literal),*)),* $(,)?) => {
        /// The concrete subclasses of `Rule`.
        #[derive(Clone, Copy, Debug, PartialEq, Eq)]
        pub enum RuleClass {
            $($(#[$doc])* $name,)*
        }

        impl RuleClass {
            /// `cls.__name__`.
            pub fn name(self) -> &'static str {
                match self {
                    $(RuleClass::$name => stringify!($name),)*
                }
            }

            /// The names of the fields after `integrand` and `variable`.
            pub fn fields(self) -> &'static [&'static str] {
                match self {
                    $(RuleClass::$name => &[$($field),*],)*
                }
            }

            /// The class called `name`.
            pub fn by_name(name: &str) -> Option<RuleClass> {
                match name {
                    $(stringify!($name) => Some(RuleClass::$name),)*
                    _ => None,
                }
            }
        }
    };
}

rule_classes! {
    /// `integrate(a, x)  ->  a*x`
    ConstantRule(),
    /// `integrate(a*f(x), x)  ->  a*integrate(f(x), x)`
    ConstantTimesRule("constant", "other", "substep"),
    /// `integrate(x**a, x)`
    PowerRule("base", "exp"),
    /// `integrate((x**a)**b, x)`
    NestedPowRule("base", "exp"),
    /// `integrate(f(x) + g(x), x) -> integrate(f(x), x) + integrate(g(x), x)`
    AddRule("substeps"),
    /// `integrate(f(g(x))*g'(x), x) -> integrate(f(u), u), u = g(x)`
    URule("u_var", "u_func", "substep"),
    /// `integrate(u(x)*v'(x), x) -> u(x)*v(x) - integrate(u'(x)*v(x), x)`
    /// (`second_step` is None when it is a substep of a CyclicPartsRule)
    PartsRule("u", "dv", "v_step", "second_step"),
    /// Apply PartsRule multiple times to integrate `exp(x)*sin(x)`
    CyclicPartsRule("parts_rules", "coefficient"),
    /// `integrate(sin(x), x) -> -cos(x)`
    SinRule(),
    /// `integrate(cos(x), x) -> sin(x)`
    CosRule(),
    /// `integrate(sec(x)*tan(x), x) -> sec(x)`
    SecTanRule(),
    /// `integrate(csc(x)*cot(x), x) -> -csc(x)`
    CscCotRule(),
    /// `integrate(sec(x)**2, x) -> tan(x)`
    Sec2Rule(),
    /// `integrate(csc(x)**2, x) -> -cot(x)`
    Csc2Rule(),
    /// `integrate(sinh(x), x) -> cosh(x)`
    SinhRule(),
    /// `integrate(cosh(x), x) -> sinh(x)`
    CoshRule(),
    /// `integrate(a**x, x) -> a**x/ln(a)`
    ExpRule("base", "exp"),
    /// `integrate(1/x, x) -> ln(x)`
    ReciprocalRule("base"),
    /// `integrate(1/sqrt(1-x**2), x) -> asin(x)`
    ArcsinRule(),
    /// `integrate(1/sqrt(1+x**2), x) -> asinh(x)`
    ArcsinhRule(),
    /// `integrate(1/sqrt(a+b*x+c*x**2), x)`
    /// `-> log(2*sqrt(c)*sqrt(a+b*x+c*x**2)+b+2*c*x)/sqrt(c)`
    ReciprocalSqrtQuadraticRule("a", "b", "c"),
    /// `integrate(poly(x)/sqrt(a+b*x+c*x**2), x)`
    SqrtQuadraticDenomRule("a", "b", "c", "coeffs"),
    /// `integrate(sqrt(a+b*x+c*x**2), x)`
    SqrtQuadraticRule("a", "b", "c"),
    /// Multiple ways to do integration.
    AlternativeRule("alternatives"),
    /// Leave the integral as is.
    DontKnowRule(),
    /// `integrate(f'(x), x) -> f(x)`
    DerivativeRule(),
    /// Rewrite integrand to another form that is easier to handle.
    RewriteRule("rewritten", "substep"),
    /// Rewrite `a+b*x+c*x**2` to `a-b**2/(4*c) + c*(x+b/(2*c))**2`
    CompleteSquareRule("rewritten", "substep"),
    PiecewiseRule("subfunctions"),
    HeavisideRule("harg", "ibnd", "substep"),
    DiracDeltaRule("n", "a", "b"),
    TrigSubstitutionRule("theta", "func", "rewritten", "substep", "restriction"),
    /// `integrate(a/(b*x**2+c), x) -> a/b / sqrt(c/b) * atan(x/sqrt(c/b))`
    ArctanRule("a", "b", "c"),
    JacobiRule("n", "a", "b"),
    GegenbauerRule("n", "a"),
    ChebyshevTRule("n"),
    ChebyshevURule("n"),
    LegendreRule("n"),
    HermiteRule("n"),
    LaguerreRule("n"),
    AssocLaguerreRule("n", "a"),
    CiRule("a", "b"),
    ChiRule("a", "b"),
    EiRule("a", "b"),
    SiRule("a", "b"),
    ShiRule("a", "b"),
    LiRule("a", "b"),
    ErfRule("a", "b", "c"),
    FresnelCRule("a", "b", "c"),
    FresnelSRule("a", "b", "c"),
    PolylogRule("a", "b"),
    UpperGammaRule("a", "e"),
    EllipticFRule("a", "d"),
    EllipticERule("a", "d"),
}

/// An instance of a `Rule` dataclass.
#[derive(Clone, Debug, PartialEq)]
pub struct Rule {
    pub class: RuleClass,
    pub integrand: Field,
    pub variable: Field,
    /// The other fields, in the order of [`RuleClass::fields`].
    pub fields: Vec<Field>,
}

fn int(i: i64) -> Expr {
    Expr::integer(i)
}

fn sqrt(e: &Expr) -> Expr {
    sqrt_with(e, None)
}

/// `f(x)` for a function of one argument.
fn f1(c: C, x: &Expr) -> Expr {
    call(c, vec![x.clone()])
}

impl Rule {
    /// `cls(integrand, variable, *fields)`.
    pub fn new(
        class: RuleClass,
        integrand: impl Into<Field>,
        variable: impl Into<Field>,
        fields: Vec<Field>,
    ) -> RuleRef {
        debug_assert_eq!(fields.len(), class.fields().len(), "{class:?}");
        Rc::new(Rule {
            class,
            integrand: integrand.into(),
            variable: variable.into(),
            fields,
        })
    }

    /// `self.<name>`.
    pub fn get(&self, name: &str) -> Option<&Field> {
        match name {
            "integrand" => Some(&self.integrand),
            "variable" => Some(&self.variable),
            _ => {
                let i = self.class.fields().iter().position(|f| *f == name)?;
                Some(&self.fields[i])
            }
        }
    }

    fn field(&self, name: &str) -> &Field {
        self.get(name).expect("a field of the class")
    }

    /// `self.contains_dont_know()`.
    pub fn contains_dont_know(&self) -> bool {
        use RuleClass as R;
        match self.class {
            R::DontKnowRule => true,
            R::ConstantTimesRule
            | R::URule
            | R::RewriteRule
            | R::CompleteSquareRule
            | R::HeavisideRule
            | R::TrigSubstitutionRule => self.field("substep").rule().contains_dont_know(),
            R::AddRule | R::CyclicPartsRule | R::AlternativeRule => self.fields[0]
                .rules()
                .iter()
                .any(|r| r.contains_dont_know()),
            R::PartsRule => {
                self.field("v_step").rule().contains_dont_know()
                    || match self.field("second_step") {
                        Field::None => false,
                        r => r.rule().contains_dont_know(),
                    }
            }
            R::PiecewiseRule => self.cases().iter().any(|(r, _)| r.contains_dont_know()),
            // AtomicRule
            _ => false,
        }
    }

    /// `PiecewiseRule.subfunctions`.
    pub fn cases(&self) -> &[(RuleRef, Field)] {
        match &self.fields[0] {
            Field::Cases(c) => c,
            Field::Exprs(v) if v.is_empty() => &[],
            _ => raise(ErrorKind::TypeError, "a rule's field that is no list"),
        }
    }

    /// `self.eval()`: the antiderivative.
    pub fn eval(&self) -> Expr {
        use RuleClass as R;
        let e = |name: &str| self.field(name).expr();
        let var = || self.variable.expr();
        let substep = || self.field("substep").rule().eval();
        match self.class {
            R::ConstantRule => self.integrand.expr() * var(),
            R::ConstantTimesRule => e("constant") * substep(),
            R::PowerRule => {
                let (base, exp) = (e("base"), e("exp"));
                let exp1 = exp.clone() + s::one();
                piecewise(vec![
                    (base.pow(&exp1) / exp1, unequality(&exp, &s::negative_one())),
                    (log(&base), s::true_()),
                ])
            }
            R::NestedPowRule => {
                let (base, exp) = (e("base"), e("exp"));
                let m = &base * &self.integrand.expr();
                piecewise(vec![
                    (
                        &m / &(&exp + &s::one()),
                        unequality(&exp, &s::negative_one()),
                    ),
                    (&m * &log(&base), s::true_()),
                ])
            }
            R::AddRule => add(self.fields[0].rules().iter().map(|r| r.eval()).collect()),
            R::URule => {
                let (u_var, u_func) = (e("u_var"), e("u_func"));
                let mut result = substep();
                if u_func.is_Pow() {
                    let (base, exp) = u_func.as_base_exp();
                    if exp == s::negative_one() {
                        // avoid needless -log(1/x) from substitution
                        result = result.subs(&log(&u_var), &-log(&base));
                    }
                }
                result.subs(&u_var, &u_func)
            }
            R::PartsRule => {
                let second = match self.field("second_step") {
                    Field::None => raise(ErrorKind::AssertionError, "second_step is None"),
                    r => r.rule(),
                };
                let v = self.field("v_step").rule().eval();
                e("u") * v - second.eval()
            }
            R::CyclicPartsRule => {
                let mut result = Vec::new();
                let mut sign = s::one();
                for rule in self.fields[0].rules() {
                    let u = rule.field("u").expr();
                    result.push(&sign * &u * rule.field("v_step").rule().eval());
                    sign = -sign;
                }
                add(result) / (s::one() - e("coefficient"))
            }
            R::SinRule => -cos(&var()),
            R::CosRule => sin(&var()),
            R::SecTanRule => f1(C::Sec, &var()),
            R::CscCotRule => -f1(C::Csc, &var()),
            R::Sec2Rule => f1(C::Tan, &var()),
            R::Csc2Rule => -f1(C::Cot, &var()),
            R::SinhRule => f1(C::Cosh, &var()),
            R::CoshRule => f1(C::Sinh, &var()),
            R::ExpRule => self.integrand.expr() / log(&e("base")),
            R::ReciprocalRule => log(&e("base")),
            R::ArcsinRule => f1(C::Asin, &var()),
            R::ArcsinhRule => f1(C::Asinh, &var()),
            R::ReciprocalSqrtQuadraticRule => {
                let (a, b, c, x) = (&e("a"), &e("b"), &e("c"), &var());
                let q = a + b * x + c * x.powi(2);
                log(&(int(2) * sqrt(c) * sqrt(&q) + b + int(2) * c * x)) / sqrt(c)
            }
            R::SqrtQuadraticDenomRule => self.eval_sqrt_quadratic_denom(),
            R::SqrtQuadraticRule => {
                match sqrt_quadratic_rule(&self.integrand.expr(), &var(), false) {
                    Some(step) => step.eval(),
                    None => raise(
                        ErrorKind::AttributeError,
                        "'NoneType' object has no attribute 'eval'",
                    ),
                }
            }
            R::AlternativeRule => self.fields[0].rules()[0].eval(),
            R::DontKnowRule => crate::concrete::integral(&self.integrand.expr(), &[var().into()]),
            R::DerivativeRule => self.eval_derivative(),
            R::RewriteRule | R::CompleteSquareRule => substep(),
            R::PiecewiseRule => piecewise(
                self.cases()
                    .iter()
                    .map(|(r, cond)| (r.eval(), cond.expr()))
                    .collect(),
            ),
            R::HeavisideRule => {
                // If we are integrating over x and the integrand has the form
                //       Heaviside(m*x+b)*g(x) == Heaviside(harg)*g(symbol)
                // then there needs to be continuity at -b/m == ibnd,
                // so we subtract the appropriate term.
                let result = substep();
                let at = result.subs(&var(), &e("ibnd"));
                f1(C::Heaviside, &e("harg")) * (result - at)
            }
            R::DiracDeltaRule => {
                let (n, a, b, x) = (e("n"), e("a"), e("b"), var());
                let arg = a + &b * &x;
                if n == s::zero() {
                    return f1(C::Heaviside, &arg) / b;
                }
                call(C::DiracDelta, vec![arg, n - s::one()]) / b
            }
            R::TrigSubstitutionRule => self.eval_trig_substitution(),
            R::ArctanRule => {
                let (a, b, c, x) = (&e("a"), &e("b"), &e("c"), &var());
                let r = sqrt(&(c / b));
                a / b / &r * f1(C::Atan, &(x / &r))
            }
            _ => self.eval_special(),
        }
    }

    /// `SqrtQuadraticDenomRule.eval`.
    fn eval_sqrt_quadratic_denom(&self) -> Expr {
        let e = |name: &str| self.field(name).expr();
        let (a, b, c, x) = (&e("a"), &e("b"), &e("c"), &self.variable.expr());
        let Field::Exprs(coeffs) = self.field("coeffs") else {
            raise(ErrorKind::AttributeError, "coeffs has no attribute 'copy'")
        };
        let mut coeffs = coeffs.clone();
        // Integrate poly/sqrt(a+b*x+c*x**2) using recursion.
        // coeffs are coefficients of the polynomial.
        // Let I_n = x**n/sqrt(a+b*x+c*x**2), then
        // I_n = A * x**(n-1)*sqrt(a+b*x+c*x**2) - B * I_{n-1} - C * I_{n-2}
        // where A = 1/(n*c), B = (2*n-1)*b/(2*n*c), C = (n-1)*a/(n*c)
        // See https://github.com/sympy/sympy/pull/23608 for proof.
        let len = coeffs.len();
        let mut result_coeffs = Vec::new();
        for i in 0..len.saturating_sub(2) {
            let n = (len - 1 - i) as i64;
            let coeff = &coeffs[i] / &(c * &int(n));
            coeffs[i + 1] = &coeffs[i + 1] - &(int(2 * n - 1) * b / int(2) * &coeff);
            coeffs[i + 2] = &coeffs[i + 2] - &(int(n - 1) * a * &coeff);
            result_coeffs.push(coeff);
        }
        let (d, e) = (&coeffs[len - 1], &coeffs[len - 2]);
        let s = sqrt(&(a + b * x + c * x.powi(2)));
        let constant = d - b * e / (int(2) * c);
        let i0 = if constant == s::zero() {
            s::zero()
        } else {
            let step = inverse_trig_rule(&(s::one() / &s), x, false).unwrap_or_else(|| {
                raise(
                    ErrorKind::AttributeError,
                    "'NoneType' object has no attribute 'eval'",
                )
            });
            constant * step.eval()
        };
        let mut terms: Vec<Expr> = result_coeffs
            .iter()
            .enumerate()
            .map(|(i, r)| r * &x.powi((len - 2 - i) as i64))
            .collect();
        terms.push(e / c);
        add(terms) * s + i0
    }

    /// `DerivativeRule.eval`.
    fn eval_derivative(&self) -> Expr {
        let d = self.integrand.expr();
        if !d.is_Derivative() {
            raise(ErrorKind::AssertionError, "the integrand is no Derivative");
        }
        let variable = self.variable.expr();
        // variable_count: (var, count) Tuples
        let mut variable_count: Vec<Expr> = d.args()[1..].to_vec();
        for vc in &mut variable_count {
            if *vc.arg(0) == variable {
                let count = vc.arg(1) - &s::one();
                *vc = crate::construct::raw(C::Tuple, vec![variable, count]);
                break;
            }
        }
        crate::derivative::derivative(d.arg(0), &variable_count)
    }

    /// `TrigSubstitutionRule.eval`.
    fn eval_trig_substitution(&self) -> Expr {
        let e = |name: &str| self.field(name).expr();
        let (theta, mut func, x) = (&e("theta"), e("func"), &self.variable.expr());
        let one = s::one();
        let (st, ct, tt) = (sin(theta), cos(theta), f1(C::Tan, theta));
        func = func.subs(&f1(C::Sec, theta), &(&one / &ct));
        func = func.subs(&f1(C::Csc, theta), &(&one / &st));
        func = func.subs(&f1(C::Cot, theta), &(&one / &tt));

        let trig = Pattern::Tag(Tag::TrigonometricFunction);
        let found = func.find(&ReplaceQuery::Type(trig));
        let [trig_function] = found.as_slice() else {
            raise(ErrorKind::AssertionError, "len(trig_function) == 1");
        };
        let relation = deps::solve(&(x - &func), trig_function);
        let [relation] = relation.as_slice() else {
            raise(ErrorKind::AssertionError, "len(relation) == 1");
        };
        let (numer, denom) = fraction(relation, false);
        let (opposite, adjacent, hypotenuse, inverse);
        if trig_function.is_cls(C::Sin) {
            adjacent = sqrt(&(denom.powi(2) - numer.powi(2)));
            opposite = numer;
            hypotenuse = denom;
            inverse = f1(C::Asin, relation);
        } else if trig_function.is_cls(C::Cos) {
            opposite = sqrt(&(denom.powi(2) - numer.powi(2)));
            adjacent = numer;
            hypotenuse = denom;
            inverse = f1(C::Acos, relation);
        } else {
            // tan
            hypotenuse = sqrt(&(denom.powi(2) + numer.powi(2)));
            opposite = numer;
            adjacent = denom;
            inverse = f1(C::Atan, relation);
        }
        let substitution = vec![
            (st, &opposite / &hypotenuse),
            (ct, &adjacent / &hypotenuse),
            (tt, &opposite / &adjacent),
            (theta.clone(), inverse),
        ];
        let result = self.field("substep").rule().eval();
        let result = subs(&result, SubsArgs::Sequence(substitution), false);
        piecewise(vec![(deps::trigsimp(&result), e("restriction"))])
    }

    /// `eval` of the rules whose answer is a special function.
    fn eval_special(&self) -> Expr {
        use RuleClass as R;
        let e = |name: &str| self.field(name).expr();
        let special = deps::special;
        let x = &self.variable.expr();
        let one = &s::one();
        let two = &int(2);
        let ne = unequality;
        let of_x = |name: &str, args: &[&Expr]| {
            let mut args: Vec<Expr> = args.iter().map(|a| (*a).clone()).collect();
            args.push(x.clone());
            special(name, args)
        };
        match self.class {
            R::JacobiRule => {
                let (n, a, b) = (&e("n"), &e("a"), &e("b"));
                let jacobi = of_x("jacobi", &[&(n + one), &(a - one), &(b - one)]);
                let nab = &(n + a + b);
                piecewise(vec![
                    (two * &jacobi / nab, ne(nab, &s::zero())),
                    (x.clone(), equality(n, &s::zero())),
                    (
                        (a + b + two) * x.powi(2) / int(4) + (a - b) * x / two,
                        equality(n, one),
                    ),
                ])
            }
            R::GegenbauerRule => {
                let (n, a) = (&e("n"), &e("a"));
                let n1 = &(n + one);
                let a1 = &(a - one);
                piecewise(vec![
                    (of_x("gegenbauer", &[n1, a1]) / (two * a1), ne(a, one)),
                    (of_x("chebyshevt", &[n1]) / n1, ne(n, &s::negative_one())),
                    (s::zero(), s::true_()),
                ])
            }
            R::ChebyshevTRule => {
                let n = &e("n");
                let (n1, n0) = (&(n + one), &(n - one));
                piecewise(vec![
                    (
                        (of_x("chebyshevt", &[n1]) / n1 - of_x("chebyshevt", &[n0]) / n0) / two,
                        ne(&abs(n), one),
                    ),
                    (x.powi(2) / two, s::true_()),
                ])
            }
            R::ChebyshevURule => {
                let n = &e("n");
                let n1 = &(n + one);
                piecewise(vec![
                    (of_x("chebyshevt", &[n1]) / n1, ne(n, &s::negative_one())),
                    (s::zero(), s::true_()),
                ])
            }
            R::LegendreRule => {
                let n = &e("n");
                (of_x("legendre", &[&(n + one)]) - of_x("legendre", &[&(n - one)]))
                    / (two * n + one)
            }
            R::HermiteRule => {
                let n1 = &(e("n") + one);
                of_x("hermite", &[n1]) / (two * n1)
            }
            R::LaguerreRule => {
                let n = &e("n");
                of_x("laguerre", &[n]) - of_x("laguerre", &[&(n + one)])
            }
            R::AssocLaguerreRule => -of_x("assoc_laguerre", &[&(e("n") + one), &(e("a") - one)]),
            R::CiRule | R::ChiRule | R::EiRule | R::SiRule | R::ShiRule => {
                let (a, b) = (&e("a"), &e("b"));
                let ax = &(a * x);
                let of_ax = |name: &str| special(name, vec![ax.clone()]);
                match self.class {
                    R::CiRule => cos(b) * of_ax("Ci") - sin(b) * of_ax("Si"),
                    R::ChiRule => f1(C::Cosh, b) * of_ax("Chi") + f1(C::Sinh, b) * of_ax("Shi"),
                    R::EiRule => exp(b) * of_ax("Ei"),
                    R::SiRule => sin(b) * of_ax("Ci") + cos(b) * of_ax("Si"),
                    _ => f1(C::Sinh, b) * of_ax("Chi") + f1(C::Cosh, b) * of_ax("Shi"),
                }
            }
            R::LiRule => {
                let (a, b) = (&e("a"), &e("b"));
                special("li", vec![a * x + b]) / a
            }
            R::ErfRule => {
                let (a, b, c) = (&e("a"), &e("b"), &e("c"));
                let four_a = &(int(4) * a);
                let root_pi = &sqrt(&s::pi());
                let factor = |r: &Expr| root_pi / r / two * exp(&(c - b.powi(2) / four_a));
                let erfi = || {
                    let r = &sqrt(a);
                    factor(r) * special("erfi", vec![(two * a * x + b) / (two * r)])
                };
                if a.is_extended_real() == Some(true) {
                    let r = &sqrt(&-a);
                    let erf = special("erf", vec![(int(-2) * a * x - b) / (two * r)]);
                    return piecewise(vec![
                        (factor(r) * erf, ops::lt(a, &s::zero())),
                        (erfi(), s::true_()),
                    ]);
                }
                erfi()
            }
            R::FresnelCRule | R::FresnelSRule => {
                let (a, b, c) = (&e("a"), &e("b"), &e("c"));
                let phase = &(b.powi(2) / (int(4) * a) - c);
                let arg = &((two * a * x + b) / sqrt(&(two * a * s::pi())));
                let fresnel = |name: &str| special(name, vec![arg.clone()]);
                let factor = sqrt(&s::pi()) / sqrt(&(two * a));
                if self.class == R::FresnelCRule {
                    factor * (cos(phase) * fresnel("fresnelc") + sin(phase) * fresnel("fresnels"))
                } else {
                    factor * (cos(phase) * fresnel("fresnels") - sin(phase) * fresnel("fresnelc"))
                }
            }
            R::PolylogRule => special("polylog", vec![e("b") + one, e("a") * x]),
            R::UpperGammaRule => {
                let (a, e) = (&e("a"), &e("e"));
                let ax = &(-a * x);
                x.pow(e) * ax.pow(&-e) * special("uppergamma", vec![e + one, ax.clone()]) / a
            }
            R::EllipticFRule => {
                let a = &e("a");
                special("elliptic_f", vec![x.clone(), e("d") / a]) / sqrt(a)
            }
            R::EllipticERule => {
                let a = &e("a");
                special("elliptic_e", vec![x.clone(), e("d") / a]) * sqrt(a)
            }
            _ => unreachable!("handled by eval"),
        }
    }
}
