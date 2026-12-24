"""Vectors for `sympy.parsing.latex.parse_latex` with its default backend.
Writes oracle/diff/core_latex.json.

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_latex.py

Needs the antlr4 runtime (see antlr_runtime.py). The message of a
LaTeXParsingError is compared too, but not that of `check_matrix_delimiters`.

Where SymPy takes "the first" of a set of symbols, the answer hangs on the hash
seed. Such an input is left out.
"""

import pathlib
import sys

import antlr_runtime  # noqa: F401
import sympy
from exprenc import vector, write

sys.path.insert(0, str(pathlib.Path(__file__).parent / "suite"))
from codec import Codec  # noqa: E402

from latex_strings import STRINGS, damaged  # noqa: E402
from sympy.parsing.latex import _parse_latex_antlr as antlr  # noqa: E402
from sympy.parsing.latex import parse_latex  # noqa: E402
from sympy.parsing.latex.errors import LaTeXParsingError  # noqa: E402


class Unstable(Exception):
    pass


def watch():
    """Raise Unstable where the order of a set decides."""
    convert_integral, substitute = antlr.handle_integral, antlr.do_subs

    def handle_integral(func):
        if not func.DIFFERENTIAL():
            integrand = (antlr.convert_add(func.additive()) if func.additive()
                         else antlr.convert_frac(func.frac()))
            names = [str(s) for s in integrand.atoms(sympy.Symbol)]
            if sum(len(s) > 1 and s[0] == "d" for s in names) > 1:
                raise Unstable
        return convert_integral(func)

    def do_subs(expr, at):
        if at.expr() and len(antlr.convert_expr(at.expr()).atoms(sympy.Symbol)) > 1:
            raise Unstable
        return substitute(expr, at)

    antlr.handle_integral, antlr.do_subs = handle_integral, do_subs


def parse(s, strict):
    try:
        return Codec().text(parse_latex(s, strict=strict))
    except LaTeXParsingError as e:
        text = str(e)
        return "LaTeXParsingError" if "of LaTeX string" in text or "in LaTeX string" in text else text


# more that parses, for the branches of the conversion
MORE = r"""
\int \frac{dx}{x} \frac{dy}{y}
\int \delta x
\int \frac{d\alpha}{\alpha^2}
x|_{x}
x^2|_{x + 1}
xy|_{3}
x^2|_{x=1}^{x=2}
(x^2 + y)|_{x=1}^{y=2}
\frac{d x + 1}{d x} y
\frac{d \sin x}{d x}
\frac{d x y}{d y}
\frac{dx^2}{dx}
\frac{d 0}{dx}
\frac{d}{dx}|_{1}
\frac{d}{dx}|_{1} x
\frac{d}{dx}|_{1}^{2} x
\frac{d}{dx}|_{x}^{2} x
\frac{\partial x^2}{\partial x}
\frac{\partial \sin(x y)}{\partial \theta}
\frac{\partial}{\partial \theta} \frac{\partial}{\partial x} f(x, \theta)
\frac{d}{dx} \frac{d}{dy} x y
\frac{\partial 0}{\partial x}
\frac{0}{\partial x}
\frac{dx}{\partial x}
\frac{\partial}{dx} x
\frac{d}{\partial x} x
\frac{da}{db}
\frac{d}{d\alpha} \alpha^2
\frac{d}{d\alpha\beta} 2
\frac{d}{dx} x!
\frac{1}{2}!
\frac11
\frac12 x
\frac1{x}
\frac{1}{x}
\frac{1}{1}
\frac{1.0}{x}
\frac{x}{0}
\frac{0}{0}
\frac{d(x = 1)}{dx}
\sin^0 x
\sin^{0} x
\sin^{-1}(x)
\sin^{-1.0} x
\sin^{1 - 2} x
\sin^n x
\arcsin^2 x
\arcsin^{-1} x
\cosh^{-1} x \tanh^{-1} x
\tanh^3(x)
\sin_2 x
\sin_2^3 x
\exp^2 x
\exp_2 x
\log^2 x
\log_2^3 x
\log^3_2 x
\log_{x} 1
\ln_3 x
\lg_3 x
\lg 100
\log 1
\log 0
\log_1 x
\sqrt{4}
\sqrt[2]{4}
\sqrt[0]{4}
\sqrt[1]{x}
\sqrt{-1}
\overline{3}
\lfloor 2.5 \rfloor
\lceil 2.5 \rceil
|{-3}|
|-3|
0!
(-1)!
\binom{5}{2}
\binom{-1}{x}
2 x 3
2 x 3 x
2 x \frac{1}{2}
y x 3
2 (x) 3
2 x 3 y
1 x 2 x 3 x 4
2 \cdot x 3
1 - 2
1 - -2
1 - 2x
1 - (-2)
1 - (x - y)
0 - x
-0
-1
-(x+y)
-(2x)
-\infty
--1
-x!
-x^2
1 = 1
1 = 2
1 < 2
2 < 1
x = x
x \neq x
1 \neq 1
x < x
x < y = z
x = y = z
x \le y \ge z
(x) = [x]
\infty = \infty
\sin x = 1
x^{2} < \infty
\sum_{x = 1}^{x} x
\sum_{2 = 1}^{3} x
\sum_{x + 1 = 1}^{3} x
\prod_{n = 1}^{\infty} 1
\sum_{n = 1}^{m} n + 1
\sum_{n = 1}^{m} n \cdot 2
\sum_{n = 1}^{m} n 2 \sin n
\int_1^2 3 dx
\int_{1}^{2} x + y
\int_a^b
\int_a^b dx
\int 3
\int 0 dx
\int x^2 y dy
\int \sin x
\int d
\int dd
\int \frac{x}{y}
\int \frac{x}{dy}
\int_0^1 \frac{dx}{x}
\int \int x dx dy
\int (\int x dx) dy
\int\limits^2_1 x
\int f(x) dx + 1
\int -x dx
\lim_{x \to 0} x + 1
\lim_{x \to 0} \sin x
\lim_{x \to \infty} x^2 y
\lim_{\theta \to 0^{+}} \theta
\lim_{x \to 0^-} \frac{1}{x}
\lim_{x \to y + 1} x
f(2)
f_1(x)
f_{12}(x, y)
\theta(x, 1)
\theta_1'(x)
\theta_{ab}(x)
f(x)(y)
f(x)^2
f^2(x)
f(x)!
x(y)
x(y + 1)
e(x)
\pi(x)
\infty(x)
\sin(x)(y)
\sin(x) y
\sin(x)^2
\sin(x) + 1
\sin x!
\sin x^2 y + 1
\sin \frac{x}{2}
\sin -x
\cos x \cdot y
\cos x / y
\cos x y z
\tan \tan x
\langle x + 1 |
|x| y |z|
|\langle x ||
\langle x | 2
2 |x \rangle
|x \rangle \langle y |
\left|x\right\rangle
\mathit{ab}_1
\mathit{ab} \mathit{ab}
\mathit{ab} ab
\mathit{a b}
\mathit{ab1}
e
i
E
I
\pi
\e
\alpha^\beta
\alpha_\beta
\alpha_{\beta + 1}
\infty^2
x_{-1}
x_{1.5}
x_{\sin y}
x_{y z}
x_{\frac{1}{2}}
x_{(y)}
x_{\alpha_{b}}
x_{y - 1}
x_{y!}
x_{|y|}
x_{1/2}
x_{\infty}
d
dx
dx dy
d\alpha
x dx
2 dx
dx^2
dx = 3
3 d x
d x_1
d_1
x : y
x : 2 / 3
x \div 2 \cdot 3
2^3^4
{x}^2
(x^2)^3
x^2!
x!^2
(x!)^2
x^{2}y^{3}
2^{-1}
2^-1
007
00.50
1,000.25
12,345,678
12,34
1 000
3.
12345678901234567890123.5
0.1 + 0.2
&= x
x &= y
x &=& y
x\, y
x\!y
{ x + y }
[ (x + 1) y ]
\{ x \} + 1
\lbrace x + 1 \rbrace
\left. x \right|_{x = 1}
\left. x \right|
\Bigl( x \Bigr)
""".strip("\n").split("\n")


def main():
    watch()
    strings = list(dict.fromkeys(STRINGS + MORE))
    strings += [s for s in damaged(strings, 700, 5) if s not in strings]
    out = []
    for i, s in enumerate(strings):
        # strict only asks whether all of the text was used
        for strict in [False, True] if i < 600 or i % 3 == 0 else [False]:
            vec = vector("parse", (s, strict), parse)
            if vec["out"] != {"error": "Unstable"}:
                out.append(vec)
    write("latex", out, "parse_latex with the ANTLR backend")


if __name__ == "__main__":
    main()
