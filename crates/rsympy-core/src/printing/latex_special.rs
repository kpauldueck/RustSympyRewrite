//! `LatexPrinter`'s methods for special functions, and for the operators of
//! `sympy.vector` and `sympy.stats`.

use super::latex::{LatexPrinter, arg, unpack, with_exp};
use super::precedence::PREC_MUL;
use super::str_of;
use crate::error::{ErrorKind, raise};
use crate::expr::Expr;

/// `F^{exp}(...)` of what is printed as `F` and `(...)`.
fn split(name: &str, tex: &str, exp: Option<&str>) -> String {
    with_exp(name.to_string(), exp) + tex
}

impl LatexPrinter {
    /// The method called `name`, if it is one of these.
    pub(super) fn special_method(&self, name: &str, e: &Expr, exp: Option<&str>) -> Option<String> {
        let p = |i: usize| self.print(arg(e, i));
        let all = || self.print_all(e.args());
        let one = || format!(r"\left({}\right)", p(0));
        let operand = |i: usize| self.parenthesize(arg(e, i), PREC_MUL, false);
        // (tex)^{exp}
        let whole = |tex: String| match exp {
            Some(exp) => format!(r"\left({tex}\right)^{{{exp}}}"),
            None => tex,
        };
        let bessel = |sym: &str| {
            let caret = sym.contains('^');
            let name = with_exp(sym.to_string(), exp.filter(|_| !caret));
            let tex = format!(r"{name}_{{{}}}\left({}\right)", p(0), p(1));
            if caret { whole(tex) } else { tex }
        };
        let prime = |name: &str| match exp {
            Some(exp) => format!(r"{{{name}^\prime}}^{{{exp}}}{}", one()),
            None => format!(r"{name}^\prime{}", one()),
        };
        let mathieu = |name: &str| {
            let [a, q, z] = unpack(e);
            let [a, q, z] = [a, q, z].map(|x| self.print(x));
            let exp = exp.filter(|x| !x.is_empty());
            with_exp(format!(r"{name}\left({a}, {q}, {z}\right)"), exp)
        };
        // the functions with their parameters below, and above in parentheses
        let polynomial = |letter: &str, above: usize, n: usize| {
            let v = all();
            if v.len() != n {
                unpack::<0>(e);
            }
            let sup = match above {
                0 => String::new(),
                _ => format!(r"^{{\left({}\right)}}", v[1..=above].join(",")),
            };
            whole(format!(
                r"{letter}_{{{}}}{sup}\left({}\right)",
                v[0],
                v[n - 1]
            ))
        };
        let harmonic = |letter: &str| {
            let [n, m, theta, phi] = unpack(e);
            let [n, m, theta, phi] = [n, m, theta, phi].map(|x| self.print(x));
            whole(format!(
                r"{letter}_{{{n}}}^{{{m}}}\left({theta},{phi}\right)"
            ))
        };
        let betainc = |operator: &str| {
            let v = all();
            let name = format!(r"\operatorname{{{operator}}}_{{({}, {})}}", v[2], v[3]);
            split(&name, &format!(r"\left({}, {}\right)", v[0], v[1]), exp)
        };
        Some(match name {
            "_print_elliptic_k" => split("K", &one(), exp),
            "_print_elliptic_f" => split(
                "F",
                &format!(r"\left({}\middle| {}\right)", p(0), p(1)),
                exp,
            ),
            "_print_elliptic_e" => {
                let tex = match e.args().len() {
                    2 => format!(r"\left({}\middle| {}\right)", p(0), p(1)),
                    _ => one(),
                };
                split("E", &tex, exp)
            }
            "_print_elliptic_pi" => {
                let tex = match e.args().len() {
                    3 => format!(r"\left({}; {}\middle| {}\right)", p(0), p(1), p(2)),
                    _ => format!(r"\left({}\middle| {}\right)", p(0), p(1)),
                };
                split(r"\Pi", &tex, exp)
            }
            "_print_beta" => {
                // Deal with unevaluated single argument beta
                let y = e.args().get(1).unwrap_or(arg(e, 0));
                let tex = format!(r"\left({}, {}\right)", str_of(arg(e, 0)), str_of(y));
                split(r"\operatorname{B}", &tex, exp)
            }
            "_print_betainc" => betainc("B"),
            "_print_betainc_regularized" => betainc("I"),
            "_print_Chi" => split(r"\operatorname{Chi}", &one(), exp),
            "_print_expint" => split(
                &format!(r"\operatorname{{E}}_{{{}}}", p(0)),
                &format!(r"\left({}\right)", p(1)),
                exp,
            ),
            "_print_fresnels" => split("S", &one(), exp),
            "_print_fresnelc" => split("C", &one(), exp),
            "_print_besselj" => bessel("J"),
            "_print_besseli" => bessel("I"),
            "_print_besselk" => bessel("K"),
            "_print_bessely" => bessel("Y"),
            "_print_yn" => bessel("y"),
            "_print_jn" => bessel("j"),
            "_print_hankel1" => bessel("H^{(1)}"),
            "_print_hankel2" => bessel("H^{(2)}"),
            "_print_hn1" => bessel("h^{(1)}"),
            "_print_hn2" => bessel("h^{(2)}"),
            "_print_airyai" => split("Ai", &one(), exp),
            "_print_airybi" => split("Bi", &one(), exp),
            "_print_airyaiprime" => prime("Ai"),
            "_print_airybiprime" => prime("Bi"),
            "_print_hyper" => {
                let (ap, bq) = (arg(e, 0).args(), arg(e, 1).args());
                let tex = format!(
                    r"{{{{}}_{{{}}}F_{{{}}}\left(\begin{{matrix}} {} \\ {} \end{{matrix}}\middle| {{{}}} \right)}}",
                    ap.len(),
                    bq.len(),
                    self.print_all(ap).join(", "),
                    self.print_all(bq).join(", "),
                    p(2)
                );
                match exp {
                    Some(_) => with_exp(format!("{{{tex}}}"), exp),
                    None => tex,
                }
            }
            "_print_meijerg" => {
                let ([an, aother], [bm, bother]) = (unpack(arg(e, 0)), unpack(arg(e, 1)));
                let len = |v: &[&Expr]| v.iter().map(|x| x.args().len()).sum::<usize>();
                let list = |x: &Expr| self.print_all(x.args()).join(", ");
                let tex = format!(
                    r"{{G_{{{}, {}}}^{{{}, {}}}\left(\begin{{matrix}} {} & {} \\{} & {} \end{{matrix}} \middle| {{{}}} \right)}}",
                    len(&[an, aother]),
                    len(&[bm, bother]),
                    len(&[bm]),
                    len(&[an]),
                    list(an),
                    list(aother),
                    list(bm),
                    list(bother),
                    p(2)
                );
                match exp {
                    Some(_) => with_exp(format!("{{{tex}}}"), exp),
                    None => tex,
                }
            }
            "_print_dirichlet_eta" => split(r"\eta", &one(), exp),
            "_print_stieltjes" => {
                let tex = match e.args().len() {
                    2 => format!(r"\gamma_{{{}}}\left({}\right)", p(0), p(1)),
                    _ => format!(r"\gamma_{{{}}}", p(0)),
                };
                with_exp(tex, exp)
            }
            "_print_lerchphi" => {
                if e.args().len() < 3 {
                    raise(
                        ErrorKind::TypeError,
                        "not enough arguments for format string",
                    );
                }
                split(r"\Phi", &format!(r"\left({}\right)", all().join(", ")), exp)
            }
            "_print_polylog" => split(
                &format!(r"\operatorname{{Li}}_{{{}}}", p(0)),
                &format!(r"\left({}\right)", p(1)),
                exp,
            ),
            "_print_jacobi" => polynomial("P", 2, 4),
            "_print_gegenbauer" => polynomial("C", 1, 3),
            "_print_legendre" => polynomial("P", 0, 2),
            "_print_assoc_legendre" => polynomial("P", 1, 3),
            "_print_hermite" => polynomial("H", 0, 2),
            "_print_laguerre" => polynomial("L", 0, 2),
            "_print_assoc_laguerre" => polynomial("L", 1, 3),
            "_print_Ynm" => harmonic("Y"),
            "_print_Znm" => harmonic("Z"),
            "_print_mathieuc" => mathieu("C"),
            "_print_mathieus" => mathieu("S"),
            "_print_mathieucprime" => mathieu(r"C^{\prime}"),
            "_print_mathieusprime" => mathieu(r"S^{\prime}"),
            "_print_SingularityFunction" => {
                let shift = self.print(&crate::ops::sub(arg(e, 0), arg(e, 1)));
                let power = p(2);
                match exp {
                    None => format!(r"{{\left\langle {shift} \right\rangle}}^{{{power}}}"),
                    Some(exp) => format!(
                        r"{{\left({{\langle {shift} \rangle}}^{{{power}}}\right)}}^{{{exp}}}"
                    ),
                }
            }
            "_print_PermutationMatrix" => format!("P_{{{}}}", p(0)),
            "_print_TensorProduct" => all().join(r" \otimes "),

            "_print_Expectation" => format!(r"\operatorname{{E}}\left[{}\right]", p(0)),
            "_print_Variance" => format!(r"\operatorname{{Var}}{}", one()),
            "_print_Covariance" => {
                format!(r"\operatorname{{Cov}}\left({}\right)", all().join(", "))
            }
            "_print_Probability" => format!(r"\operatorname{{P}}{}", one()),

            "_print_Cross" => format!(r"{} \times {}", operand(0), operand(1)),
            "_print_Dot" => format!(r"{} \cdot {}", operand(0), operand(1)),
            "_print_Curl" => format!(r"\nabla\times {}", operand(0)),
            "_print_Divergence" => format!(r"\nabla\cdot {}", operand(0)),
            "_print_Gradient" => format!(r"\nabla {}", operand(0)),
            "_print_Laplacian" => format!(r"\Delta {}", operand(0)),
            _ => return None,
        })
    }
}
