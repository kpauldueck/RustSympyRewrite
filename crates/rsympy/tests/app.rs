//! What the homework application calls in SymPy today or plans to, by the
//! audit of it, with nothing but the API. The answers are SymPy's.
//! docs/API.md has the table of what replaces what.

use rsympy::functions::{abs, atan2, binomial, complex_infinity, infinity, not_a_number, pi, sin};
use rsympy::geometry::*;
use rsympy::units::{amount, unit};
use rsympy::*;

fn x() -> Expr {
    symbol("x")
}

fn text_of(e: Expr) -> String {
    e.to_string()
}

fn list(v: Vec<Expr>) -> String {
    v.into_iter().map(text_of).collect::<Vec<_>>().join(", ")
}

fn lark(text: &str) -> Result<Expr> {
    Parser::new()
        .latex_backend(LatexBackend::Lark)
        .parse_latex(text)
}

/// Whether the student is asked to write it otherwise.
fn refused(text: &str, variables: &[&str]) -> Result<String> {
    let reader = Parser::new().latex_backend(LatexBackend::Lark);
    let got = reader.only(variables.iter().copied()).parse_latex(text);
    Ok(got.is_err_and(|e| e.is_unreadable()).to_string())
}

macro_rules! cases {
    ($($what:literal: $answer:literal => $code:expr;)*) => {$(
        let answer = || -> Result<String> { $code };
        let got = answer();
        assert_eq!(got.as_deref(), Ok($answer), $what);
    )*};
}

#[test]
fn reads_and_compares() {
    cases! {
        "lark": "(x**2 - 1)/(x - 1)" => Ok(text_of(lark(r"\frac{x^2-1}{x-1}")?));
        "PICONST": "2*pi" => Ok(text_of(subs(lark("2 P")?, symbol("P"), pi())?));
        "free symbols": "a,b,x" => {
            let mut v: Vec<String> = parse("a*x+b")?.free_symbols().into_iter().map(text_of).collect();
            v.sort();
            Ok(v.join(","))
        };
        "implicit": "2*x*sin(x) + 3*x + 3" =>
            Ok(text_of(Parser::new().implicit_multiplication().parse("2x sin x + 3(x+1)")?));
        "subscripts": "e + x_{1}" => Ok(text_of(lark("x_1 + e")?));
        "equivalent": "true true" =>
            Ok(format!("{} {}", equivalent(parse("sin(2*x)")?, parse("2*sin(x)*cos(x)")?)?, expand(parse("(x+1)**2")?)? == expand(parse("x**2+2*x+1")?)?));
        "non finite": "true true true" => {
            let e = parse("oo - oo")?;
            Ok(format!("{} {} {}", e.has(&not_a_number()), parse("1/0")? == complex_infinity(), parse("oo")? == infinity()))
        };
        "latex ln": r"\ln{\left(x \right)}" =>
            latex_with(parse("log(x)")?, [("ln_notation", true.into())]);
    }
}

#[test]
fn marks() {
    cases! {
        "Float": "sqrt(x) - 138629436111989/100000000000000" =>
            Ok(text_of(exact(parse("x**0.5 + log(0.25)")?)?));
        "relation": "StrictLessThan 2*x 4" => {
            let e = parse("2*x < 4")?;
            Ok(format!("{} {} {}", e.class_name(), e.arg(0), e.arg(1)))
        };
        "relation decided": "BooleanTrue" => Ok(parse("1 < 2")?.class_name().into());
        "fraction": "6*x 4*x + 2 2" => {
            let e = parse("6*x/(4*x+2)")?;
            Ok(format!("{} {} {}", numer(&e)?, denom(&e)?, gcd(numer(&e)?, denom(&e)?)?))
        };
        "endpoints": r"8 4.18406793761324 \operatorname{asin}{\left(\frac{1}{3} \right)} + \sqrt{2} e" => {
            let e = parse("asin(1/3) + sqrt(2)*E")?;
            Ok(format!("{} {} {}", e.preorder().len(), evalf(&e, 15)?, latex(e)?))
        };
        "inequality_2d": "-2" =>
            Ok(to_f64(subs_all(parse("2*x - y")?, &[(x(), rational(1, 2)), (symbol("y"), 3.into())])?)?.to_string());
        "graph": "2*sqrt(2)" => Ok(text_of(subs(lark(r"\sqrt{x}")?, x(), 8)?));
    }
}

#[test]
fn checks_the_course() {
    cases! {
        "real roots": "-sqrt(2), 0, sqrt(2)" => Ok(list(real_roots(parse("x**3 - 2*x")?)?));
        "Poly": "1/2, 0, -3" => Ok(list(coefficients(parse("x**2/2 - 3")?, x())?));
        "singularities": "{-2, 2}" =>
            Ok(text_of(sets::singularities(parse("(x+1)/(x**2-4)")?, x())?));
        "Interval": "{1}" =>
            Ok(text_of(sets::intersection(sets::interval(0, 5)?, sets::finite(&[1.into(), 7.into()])?)?));
        "radical": "Mul(Integer(2), Pow(Integer(50), Rational(1, 2)))" =>
            srepr(Parser::new().as_written().parse("2*sqrt(50)")?);
        "count_ops": "4" => Ok(count_ops(parse("x**2 + 2*x + 1")?)?.to_string());
    }
}

#[test]
fn refuses_what_would_be_misread() {
    cases! {
        "sign of a text program": "not allowed here: ×; write * for a product" => {
            Ok(Parser::new().only(["x"]).parse("3 × x").unwrap_err().to_string())
        };
        "two readings": "cannot read this: it can be read in 2 ways, such as 7*sin(12*x + 12) and 7*sin(12*x) + 12" => {
            Ok(lark(r"7\sin(12x) + 12").unwrap_err().to_string())
        };
        "one reading": "7*sin(12*x) + 12" => Parser::new().parse_latex(r"7\sin(12x) + 12").map(text_of);
        "Delta refused": "true" => refused(r"\Delta x", &["x"]);
        "dy/dx refused": "true" => refused(r"\frac{dy}{dx}", &["x", "y"]);
        "overline refused": "true" => refused(r"\overline{AB}", &["A", "B"]);
        "vec refused": "true" => refused(r"\vec{v}", &["v"]);
        "e power": "400*e**log(0.75*t)" =>
            Ok(lark(r"400e^{\ln(0.75)t}").map_or_else(|e| format!("{e:.60}"), text_of));
        "ln sqrt in two ways": "true" => refused(r"\ln\sqrt{x}^{2}", &["x"]);
    }
}

#[test]
fn precalculus() {
    cases! {
        "positive": "x true" => {
            let p = symbol_with("x", &[(Fact::Positive, true)])?;
            let r = Parser::new().name("x", &p);
            Ok(format!("{} {}", text_of(r.parse("sqrt(x**2)")?), equivalent(expand_log(r.parse("log(x**2)")?)?, r.parse("2*log(x)")?)?))
        };
        "domain": "Union(Interval.open(-oo, 1), Interval.open(1, oo))" =>
            Ok(text_of(sets::continuous_domain(parse("(x**2-1)/(x-1)")?, x(), sets::reals())?));
        "fu": "1 sin(2*x) 2*sin(x)*cos(x)" =>
            Ok(format!("{} {} {}", fu(parse("sin(x)**2+cos(x)**2")?)?, trigsimp(parse("2*sin(x)*cos(x)")?)?, expand_trig(parse("sin(2*x)")?)?));
        "solveset": "{pi/6, 5*pi/6}" =>
            Ok(text_of(solveset(parse("2*sin(x) - 1")?, x(), sets::interval(0, 2 * pi())?)?));
        "solveset ineq": "Interval.open(pi/6, 5*pi/6)" =>
            Ok(text_of(solveset(gt(sin(x())?, rational(1, 2))?, x(), sets::interval(0, 2 * pi())?)?));
        "nroots": "1.3247180, -0.66235898 - 0.56227951*I, -0.66235898 + 0.56227951*I" =>
            Ok(list(nroots(parse("x**3 - x - 1")?, 8)?));
        "limit": "3" => Ok(text_of(limit(parse("(3*x**2+1)/(x**2-5)")?, x(), infinity())?));
        "sum": "n*(2*a + d*n - d)/2" =>
            Ok(text_of(factor(summation(parse("a + d*k")?, symbol("k"), 0, symbol("n") - 1)?)?));
        "rsolve": "3*n + 5" => {
            let y = |n: Expr| apply("a", [n]);
            let n = symbol("n");
            Ok(text_of(rsolve(y(&n + 1)? - y(n.clone())? - 3, y(n)?, &[(y(0.into())?, 5.into())])?))
        };
    }
}

#[test]
fn matrices() {
    cases! {
        "matrix": "10 3/5 20 2" => {
            let m = Matrix::new([[4, 7], [2, 6]])?;
            Ok(format!("{} {} {} {}", m.det()?, m.inverse()?.get(0, 0).unwrap(), m.mul(&m)?.get(1, 0).unwrap(), m.transpose()?.get(0, 1).unwrap()))
        };
        "steady state": "2 781/1000" => {
            let m = Matrix::new([[rational(9, 10), rational(1, 5)], [rational(1, 10), rational(4, 5)]])?;
            let v = m.eigenvectors()?;
            let one = v.iter().find(|v| v.0 == 1.into()).unwrap();
            Ok(format!("{} {}", one.2[0].get(0, 0).unwrap(), m.pow(3)?.mul(&Matrix::column([1, 0])?)?.get(0, 0).unwrap()))
        };
        "exact": "1/3" =>
            Ok(text_of(Matrix::new([[parse("0.333333333333333")?]])?.map(nsimplify)?.get(0, 0).unwrap()));
    }
}

#[test]
fn geometry_and_chance() {
    cases! {
        "triangle": "Point2D(2, 1) Point2D(4*(1 + sqrt(10))/(sqrt(10) + 4 + 3*sqrt(2)), 12/(sqrt(10) + 4 + 3*sqrt(2))) Point2D(1, 1) Point2D(5/3, 1) 6" => {
            let t = triangle(point(0, 0)?, point(4, 0)?, point(1, 3)?)?;
            Ok(format!("{} {} {} {} {}", circumcenter(&t)?, incenter(&t)?, orthocenter(&t)?, centroid(&t)?, area(&t)?))
        };
        "lines": "true true sqrt(5)" => {
            let l = line(point(0, 0)?, point(1, 2)?)?;
            let m = line(point(0, 1)?, point(1, 3)?)?;
            Ok(format!("{} {} {}", is_parallel(&l, &m)?, is_perpendicular(&l, line(point(0, 0)?, point(-2, 1)?)?)?, distance(point(3, 1)?, &l)?))
        };
        "circle": "Point2D(-4, 3) Point2D(4, 3) 2" => {
            let c = circle(point(0, 0)?, 5)?;
            let v = intersection(&c, line(point(0, 3)?, point(1, 3)?)?)?;
            let t = tangent_lines(&c, point(5, 5)?)?.len();
            Ok(format!("{} {} {t}", v[0], v[1]))
        };
        "similar": "true true" => {
            let a = triangle(point(0, 0)?, point(3, 0)?, point(0, 4)?)?;
            Ok(format!("{} {}", is_similar(&a, scale(&a, 2, 2, point(0, 0)?)?)?, polygon(&[point(0, 0)?, point(1, 0)?, point(0, 1)?])? == polygon(&[point(1, 0)?, point(0, 1)?, point(0, 0)?])?))
        };
        "moves": "Point2D(2, 1) Point2D(-2, 1) Point2D(4, 1)" => {
            let p = point(1, 2)?;
            Ok(format!("{} {} {}", reflect(&p, line(point(0, 0)?, point(1, 1)?)?)?, rotate(&p, pi() / 2, point(0, 0)?)?, translate(&p, 3, -1)?))
        };
        "symbolic": "sqrt(a**2 + b**2) -b/a" => {
            let [a, b] = symbols(["a", "b"]);
            Ok(format!("{} {}", distance(point(&a, 0)?, point(0, &b)?)?, slope(line(point(&a, 0)?, point(0, &b)?)?)?))
        };
        "stats": "3/4" => {
            let die = stats::die("X", 6)?;
            Ok(text_of(stats::probability_given(gt(&die, 3)?, gt(&die, 2)?)?))
        };
        "FiniteRV": "7/4 3/16" => {
            let table = [(1.into(), rational(1, 4)), (2.into(), rational(3, 4))];
            let x = stats::finite("X", &table)?;
            Ok(format!("{} {}", stats::expectation(&x)?, stats::variance(x)?))
        };
        "other variables": "105/512 1/2 3 10 1/2" => {
            let some = stats::binomial("B", 10, rational(1, 2))?;
            let good = stats::hypergeometric("H", 10, 5, 2)?;
            let all = [
                stats::probability(eq(some, 4)?)?,
                stats::probability(gt(stats::normal("N", 3, 2)?, 3)?)?,
                stats::expectation(stats::poisson("K", 3)?)?,
                stats::expectation(stats::geometric("G", rational(1, 10))?)?,
                stats::expectation(good)? / 2,
            ];
            Ok(all.map(text_of).join(" "))
        };
        "distribution": "[(1, 1/2), (2, 1/2)]" => {
            let rows = stats::distribution(stats::die("X", 2)?)?;
            let rows = rows.iter().map(|(x, p)| format!("({x}, {p})"));
            Ok(format!("[{}]", rows.collect::<Vec<_>>().join(", ")))
        };
        "binomial": "120" => Ok(text_of(binomial(10, 3)?));
    }
}

#[test]
fn physics() {
    cases! {
        "units": "Some(\"10\")" => {
            let q = 36 * unit("km")? / unit("hour")?;
            Ok(format!("{:?}", amount(q, unit("m")? / unit("s")?)?.map(text_of)))
        };
        "newton": "Some(\"5\")" =>
            Ok(format!("{:?}", amount(5 * unit("newton")?, unit("joule")? / unit("m")?)?.map(text_of)));
        "dimension": "None" => Ok(format!("{:?}", amount(5 * unit("newton")?, unit("joule")?)?));
        "vectors": "5 25 0.92730" => {
            let v = Matrix::column([3, 4])?;
            Ok(format!("{} {} {}", v.norm()?, v.dot(&v)?, evalf(atan2(4, 3)?, 5)?))
        };
        "kinematics": "2*sqrt(61), -2*sqrt(61)" => {
            let [v, t] = symbols(["v", "t"]);
            let r = solve_system(&[&v - 2 - 3 * &t, 40 - (2 * &t + rational(3, 2) * t.powi(2))], &[v.clone(), t])?;
            Ok(r.iter().map(|r| text_of(r.get(&v).unwrap().clone())).collect::<Vec<_>>().join(", "))
        };
        "nsolve": "0.739085133215161" => Ok(text_of(nsolve(parse("cos(x)-x")?, x(), 1)?));
        "precision": "True" => {
            let d = abs(parse("9.79 - 9.8").and_then(exact)?)?;
            Ok(text_of(le(d, rational(1, 20))?))
        };
        "Delta": "Delta_x/Delta_t" => Ok(text_of(symbol("Delta_x") / symbol("Delta_t")));
        "subscript": "a*t + v_{0}" => lark(r"v_{0} + a t").map(text_of);
    }
}
