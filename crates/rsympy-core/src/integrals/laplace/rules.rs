//! The rule tables `_laplace_build_rules` and `_inverse_laplace_build_rules`,
//! as SymPy writes them (see [`crate::integrals::pyexpr`]). The comments are
//! SymPy's: the numbers of the rules in Bateman's Tables of Integral
//! Transforms.

/// A rule of `_laplace_build_rules`. (Its preparation function is always
/// `_laplace_deep_collect`.)
pub(super) struct Rule {
    /// The time domain pattern.
    pub t_dom: &'static str,
    /// The frequency domain replacement.
    pub s_dom: &'static str,
    /// The condition for the rule to be applied.
    pub check: &'static str,
    /// The convergence plane.
    pub plane: &'static str,
}

impl Rule {
    /// The replacement, or the right one where SymPy's is wrong and
    /// [`fixes`](rsympy_num::fixes) are on.
    pub fn s_dom(&self) -> &'static str {
        let right = REPAIRED.iter().find(|(t_dom, _)| *t_dom == self.t_dom);
        match right {
            Some((_, right)) if rsympy_num::fixes::on() => right,
            _ => self.s_dom,
        }
    }
}

/// What the wrong rows should say (`docs/SYMPY_MISTAKES.md`).
static REPAIRED: &[(&str, &str)] = &[
    ("1/(a*t+b)", "-exp(b/a*s)*Ei(-b/a*s)/a"),
    (
        "(a*t+b)**(-S(3)/2)",
        "2*b**(-S(1)/2)/a-2*(pi*s/a)**(S(1)/2)*exp(b/a*s)*erfc(sqrt(b/a*s))/a",
    ),
    (
        "1/(a*sqrt(t) + t**(3/2))",
        "pi*a**(-S(1)/2)*exp(a*s)*erfc(sqrt(a*s))",
    ),
    (
        "(a*t+b)**n",
        "a**n*uppergamma(n+1, b/a*s)*exp(b/a*s)/s**(n+1)",
    ),
    ("t**n/(t+a)", "a**n*gamma(n+1)*uppergamma(-n, a*s)*exp(a*s)"),
    (
        "t*exp(-a*t**2)",
        "1/(2*a)-sqrt(pi)*s*exp(s**2/4/a)*erfc(s/sqrt(4*a))/(4*a**(S(3)/2))",
    ),
    ("log(a*t+b)", "(log(b)-exp(b/a*s)*Ei(-b/a*s))/s"),
    (
        "besselj(0, a*sqrt(t**2+b*t))",
        "exp(b*(s-sqrt(s**2+a**2))/2)/sqrt(s**2+a**2)",
    ),
];

const fn rule(
    t_dom: &'static str,
    s_dom: &'static str,
    check: &'static str,
    plane: &'static str,
) -> Rule {
    Rule {
        t_dom,
        s_dom,
        check,
        plane,
    }
}

/// The variables are the Dummies `t` and `s` and the Wilds `a`, `b`, `n`,
/// `tau` and `omega`, which exclude `t`.
pub(super) static LAPLACE_RULES: &[Rule] = &[
    rule("a", "a/s", "S.true", "S.Zero"), // 4.2.1
    rule(
        "DiracDelta(a*t-b)",
        "exp(-s*b/a)/Abs(a)",
        "Or(And(a > 0, b >= 0), And(a < 0, b <= 0))",
        "S.NegativeInfinity",
    ), // Not in Bateman54
    rule(
        "DiracDelta(a*t-b)",
        "S(0)",
        "Or(And(a < 0, b >= 0), And(a > 0, b <= 0))",
        "S.NegativeInfinity",
    ), // Not in Bateman54
    rule(
        "Heaviside(a*t-b)",
        "exp(-s*b/a)/s",
        "And(a > 0, b > 0)",
        "S.Zero",
    ), // 4.4.1
    rule(
        "Heaviside(a*t-b)",
        "(1-exp(-s*b/a))/s",
        "And(a < 0, b < 0)",
        "S.Zero",
    ), // 4.4.1
    rule("Heaviside(a*t-b)", "1/s", "And(a > 0, b <= 0)", "S.Zero"), // 4.4.1
    rule("Heaviside(a*t-b)", "0", "And(a < 0, b > 0)", "S.Zero"), // 4.4.1
    rule("t", "1/s**2", "S.true", "S.Zero"), // 4.2.3
    rule(
        "1/(a*t+b)",
        "-exp(-b/a*s)*Ei(-b/a*s)/a",
        "Abs(arg(b/a)) < pi",
        "S.Zero",
    ), // 4.2.6
    rule(
        "1/sqrt(a*t+b)",
        "sqrt(a*pi/s)*exp(b/a*s)*erfc(sqrt(b/a*s))/a",
        "Abs(arg(b/a)) < pi",
        "S.Zero",
    ), // 4.2.18
    rule(
        "(a*t+b)**(-S(3)/2)",
        "2*b**(-S(1)/2)-2*(pi*s/a)**(S(1)/2)*exp(b/a*s) * erfc(sqrt(b/a*s))/a",
        "Abs(arg(b/a)) < pi",
        "S.Zero",
    ), // 4.2.20
    rule(
        "sqrt(t)/(t+b)",
        "sqrt(pi/s)-pi*sqrt(b)*exp(b*s)*erfc(sqrt(b*s))",
        "Abs(arg(b)) < pi",
        "S.Zero",
    ), // 4.2.22
    rule(
        "1/(a*sqrt(t) + t**(3/2))",
        "pi*a**(S(1)/2)*exp(a*s)*erfc(sqrt(a*s))",
        "S.true",
        "S.Zero",
    ), // Not in Bateman54
    rule("t**n", "gamma(n+1)/s**(n+1)", "n > -1", "S.Zero"), // 4.3.1
    rule(
        "(a*t+b)**n",
        "uppergamma(n+1, b/a*s)*exp(-b/a*s)/s**(n+1)/a",
        "And(n > -1, Abs(arg(b/a)) < pi)",
        "S.Zero",
    ), // 4.3.4
    rule(
        "t**n/(t+a)",
        "a**n*gamma(n+1)*uppergamma(-n, a*s)",
        "And(n > -1, Abs(arg(a)) < pi)",
        "S.Zero",
    ), // 4.3.7
    rule("exp(a*t-tau)", "exp(-tau)/(s-a)", "S.true", "re(a)"), // 4.5.1
    rule("t*exp(a*t-tau)", "exp(-tau)/(s-a)**2", "S.true", "re(a)"), // 4.5.2
    rule(
        "t**n*exp(a*t)",
        "gamma(n+1)/(s-a)**(n+1)",
        "re(n) > -1",
        "re(a)",
    ), // 4.5.3
    rule(
        "exp(-a*t**2)",
        "sqrt(pi/4/a)*exp(s**2/4/a)*erfc(s/sqrt(4*a))",
        "re(a) > 0",
        "S.Zero",
    ), // 4.5.21
    rule(
        "t*exp(-a*t**2)",
        "1/(2*a)-2/sqrt(pi)/(4*a)**(S(3)/2)*s*erfc(s/sqrt(4*a))",
        "re(a) > 0",
        "S.Zero",
    ), // 4.5.22
    rule(
        "exp(-a/t)",
        "2*sqrt(a/s)*besselk(1, 2*sqrt(a*s))",
        "re(a) >= 0",
        "S.Zero",
    ), // 4.5.25
    rule(
        "sqrt(t)*exp(-a/t)",
        "S(1)/2*sqrt(pi/s**3)*(1+2*sqrt(a*s))*exp(-2*sqrt(a*s))",
        "re(a) >= 0",
        "S.Zero",
    ), // 4.5.26
    rule(
        "exp(-a/t)/sqrt(t)",
        "sqrt(pi/s)*exp(-2*sqrt(a*s))",
        "re(a) >= 0",
        "S.Zero",
    ), // 4.5.27
    rule(
        "exp(-a/t)/(t*sqrt(t))",
        "sqrt(pi/a)*exp(-2*sqrt(a*s))",
        "re(a) > 0",
        "S.Zero",
    ), // 4.5.28
    rule(
        "t**n*exp(-a/t)",
        "2*(a/s)**((n+1)/2)*besselk(n+1, 2*sqrt(a*s))",
        "re(a) > 0",
        "S.Zero",
    ), // 4.5.29
    rule(
        "exp(-a*exp(-t))",
        "a**(-s)*lowergamma(s, a)",
        "S.true",
        "S.Zero",
    ), // 4.5.36
    rule(
        "exp(-a*exp(t))",
        "a**s*uppergamma(-s, a)",
        "re(a) > 0",
        "S.Zero",
    ), // 4.5.37
    rule(
        "log(a*t)",
        "-log(exp(S.EulerGamma)*s/a)/s",
        "a > 0",
        "S.Zero",
    ), // 4.6.1
    rule(
        "log(1+a*t)",
        "-exp(s/a)/s*Ei(-s/a)",
        "Abs(arg(a)) < pi",
        "S.Zero",
    ), // 4.6.4
    rule(
        "log(a*t+b)",
        "(log(b)-exp(s/b/a)/s*a*Ei(-s/b))/s*a",
        "And(a > 0, Abs(arg(b)) < pi)",
        "S.Zero",
    ), // 4.6.5
    rule(
        "log(t)/sqrt(t)",
        "-sqrt(pi/s)*log(4*s*exp(S.EulerGamma))",
        "S.true",
        "S.Zero",
    ), // 4.6.9
    rule(
        "t**n*log(t)",
        "gamma(n+1)*s**(-n-1)*(digamma(n+1)-log(s))",
        "re(n) > -1",
        "S.Zero",
    ), // 4.6.11
    rule(
        "log(a*t)**2",
        "(log(exp(S.EulerGamma)*s/a)**2+pi**2/6)/s",
        "a > 0",
        "S.Zero",
    ), // 4.6.13
    rule(
        "sin(omega*t)",
        "omega/(s**2+omega**2)",
        "S.true",
        "Abs(im(omega))",
    ), // 4.7.1
    rule(
        "Abs(sin(omega*t))",
        "omega/(s**2+omega**2)*coth(pi*s/2/omega)",
        "omega > 0",
        "S.Zero",
    ), // 4.7.2
    rule(
        "sin(omega*t)/t",
        "atan(omega/s)",
        "S.true",
        "Abs(im(omega))",
    ), // 4.7.16
    rule(
        "sin(omega*t)**2/t",
        "log(1+4*omega**2/s**2)/4",
        "S.true",
        "2*Abs(im(omega))",
    ), // 4.7.17
    rule(
        "sin(omega*t)**2/t**2",
        "omega*atan(2*omega/s)-s*log(1+4*omega**2/s**2)/4",
        "S.true",
        "2*Abs(im(omega))",
    ), // 4.7.20
    rule(
        "cos(omega*t)",
        "s/(s**2+omega**2)",
        "S.true",
        "Abs(im(omega))",
    ), // 4.7.43
    rule(
        "cos(omega*t)**2",
        "(s**2+2*omega**2)/(s**2+4*omega**2)/s",
        "S.true",
        "2*Abs(im(omega))",
    ), // 4.7.45
    rule(
        "sin(a*t)*sin(b*t)",
        "2*a*b*s/(s**2+(a+b)**2)/(s**2+(a-b)**2)",
        "S.true",
        "Abs(im(a))+Abs(im(b))",
    ), // 4.7.78
    rule(
        "cos(a*t)*sin(b*t)",
        "b*(s**2-a**2+b**2)/(s**2+(a+b)**2)/(s**2+(a-b)**2)",
        "S.true",
        "Abs(im(a))+Abs(im(b))",
    ), // 4.7.79
    rule(
        "cos(a*t)*cos(b*t)",
        "s*(s**2+a**2+b**2)/(s**2+(a+b)**2)/(s**2+(a-b)**2)",
        "S.true",
        "Abs(im(a))+Abs(im(b))",
    ), // 4.7.80
    rule("sinh(a*t)", "a/(s**2-a**2)", "S.true", "Abs(re(a))"), // 4.9.1
    rule("cosh(a*t)", "s/(s**2-a**2)", "S.true", "Abs(re(a))"), // 4.9.2
    rule(
        "sinh(a*t)**2",
        "2*a**2/(s**3-4*a**2*s)",
        "S.true",
        "2*Abs(re(a))",
    ), // 4.9.3
    rule(
        "cosh(a*t)**2",
        "(s**2-2*a**2)/(s**3-4*a**2*s)",
        "S.true",
        "2*Abs(re(a))",
    ), // 4.9.4
    rule("sinh(a*t)/t", "log((s+a)/(s-a))/2", "S.true", "Abs(re(a))"), // 4.9.12
    rule(
        "t**n*sinh(a*t)",
        "gamma(n+1)/2*((s-a)**(-n-1)-(s+a)**(-n-1))",
        "n > -2",
        "Abs(a)",
    ), // 4.9.18
    rule(
        "t**n*cosh(a*t)",
        "gamma(n+1)/2*((s-a)**(-n-1)+(s+a)**(-n-1))",
        "n > -1",
        "Abs(a)",
    ), // 4.9.19
    rule(
        "erf(a*t)",
        "exp(s**2/(2*a)**2)*erfc(s/(2*a))/s",
        "4*Abs(arg(a)) < pi",
        "S.Zero",
    ), // 4.12.2
    rule(
        "besselj(n, a*t)",
        "a**n/(sqrt(s**2+a**2)*(s+sqrt(s**2+a**2))**n)",
        "re(n) > -1",
        "Abs(im(a))",
    ), // 4.14.1
    rule(
        "t**b*besselj(n, a*t)",
        "2**n/sqrt(pi)*gamma(n+S.Half)*a**n*(s**2+a**2)**(-n-S.Half)",
        "And(re(n) > -S.Half, Eq(b, n))",
        "Abs(im(a))",
    ), // 4.14.7
    rule(
        "t**b*besselj(n, a*t)",
        "2**(n+1)/sqrt(pi)*gamma(n+S(3)/2)*a**n*s*(s**2+a**2)**(-n-S(3)/2)",
        "And(re(n) > -1, Eq(b, n+1))",
        "Abs(im(a))",
    ), // 4.14.8
    rule(
        "besselj(0, a*sqrt(t**2+b*t))",
        "exp(b*s-b*sqrt(s**2+a**2))/sqrt(s**2+a**2)",
        "Abs(arg(b)) < pi",
        "Abs(im(a))",
    ), // 4.15.19
    rule(
        "besseli(n, a*t)",
        "a**n/(sqrt(s**2-a**2)*(s+sqrt(s**2-a**2))**n)",
        "re(n) > -1",
        "Abs(re(a))",
    ), // 4.16.1
    rule(
        "t**b*besseli(n, a*t)",
        "2**n/sqrt(pi)*gamma(n+S.Half)*a**n*(s**2-a**2)**(-n-S.Half)",
        "And(re(n) > -S.Half, Eq(b, n))",
        "Abs(re(a))",
    ), // 4.16.6
    rule(
        "t**b*besseli(n, a*t)",
        "2**(n+1)/sqrt(pi)*gamma(n+S(3)/2)*a**n*s*(s**2-a**2)**(-n-S(3)/2)",
        "And(re(n) > -1, Eq(b, n+1))",
        "Abs(re(a))",
    ), // 4.16.7
    rule(
        "bessely(0, a*t)",
        "-2/pi*asinh(s/a)/sqrt(s**2+a**2)",
        "S.true",
        "Abs(im(a))",
    ), // 4.15.44
    rule(
        "besselk(0, a*t)",
        "log((s + sqrt(s**2-a**2))/a)/(sqrt(s**2-a**2))",
        "S.true",
        "-re(a)",
    ), // 4.16.23
];

/// `_ILT_rules`: the frequency domain pattern and the time domain
/// replacement. (SymPy's rules also have a condition, always true, and a
/// preparation function and factor that do nothing.) The variables are the
/// Dummies `s` and `t` and the Wilds `a`, `b` and `c`, which exclude `s`.
pub(super) static INVERSE_RULES: &[(&str, &str)] = &[
    ("a/s", "a"),
    ("b*(s+a)**(-c)", "t**(c-1)*exp(-a*t)/gamma(c)"),
    ("1/(s**2+a**2)**2", "(sin(a*t) - a*t*cos(a*t))/(2*a**3)"),
    // The next two rules must be there in that order. For the second
    // one, the condition would be a != 0 or, respectively, to take the
    // limit a -> 0 after the transform if a == 0. It is much simpler if
    // the case a == 0 has its own rule.
    ("1/(s**b)", "t**(b - 1)/gamma(b)"),
    ("1/(s*(s+a)**b)", "lowergamma(b, a*t)/(a**b*gamma(b))"),
];
