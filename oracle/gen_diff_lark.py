"""Differential vectors for SymPy's Lark LaTeX parser
(`sympy.parsing.latex.lark`).

    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/gen_diff_lark.py

Writes oracle/diff/core_lark.json, replayed by
crates/rsympy-core/tests/diff_lark.rs. Three kinds of vector:

- `tree`: the parse tree Lark makes as text, with every reading in order;
- `parse`: `parse_latex_lark(s)`, with `evaluate` on or off. An ambiguous
  text gives a `lark.Tree` of results, written `("Tree", name, children...)`;
- `check`: `parse_latex(s, backend="lark")`, which looks at the matrix
  delimiters first.

The inputs are written by hand for each rule of the grammar, or put together
at random (with a fixed seed) from such pieces, some of them broken.
"""

import pathlib
import random
import sys
import warnings

import lark
import sympy as sp

from exprenc import vector, write

sys.path.insert(0, str(pathlib.Path(__file__).parent / "suite"))
from codec import Codec, Unencodable  # noqa: E402

from sympy.parsing.latex import parse_latex  # noqa: E402
from sympy.parsing.latex.lark import latex_parser, parse_latex_lark  # noqa: E402

# (sympy.physics.quantum renames `adjoint`, and is only imported when needed)
import sympy.physics.quantum  # noqa: E402

sp.adjoint.__name__ = "adjoint"
del sp.adjoint._sympyrepr

# Longer answers say nothing new, and an ambiguous text has very long ones.
MAX_ANSWER = 1500

SINGLE = r"""
x|x'|x''|xy|\alpha|\alpha'|\varepsilon|\vartheta'|\varphi|\iota|\pi|\Gamma|\sigma
x_1|x_{1}|x_{12}|x_12|x_ab|x_{ab}|x'_{ab'}|x_\alpha|x_{\alpha'}|x_{\varphi}|x_{\alpha
\alpha_1|\alpha_{ab}|\varphi_\varrho|\varphi_{\varrho''}|\alpha'_{\beta'}'|x_{a b}|x_{1a}|x_{a1}
\mathit{foo}|\mathit{foo bar}|\mathit{foo'}'|\mathit{ foo }|\mathit{foo2}|\mathit{}|\mathit{x}|\mathit{\alpha}
\mathit{x} + x|\mathit{x}' + x'|\mathit{x'} + x'|\mathit{foo} + \mathit{foo}|\mathit{alpha} + \alpha
0|1|12|1.5|1.|.5|1.50|007|12345678901234567890|0.1234567890123456789|1,5|1 2|1 . 2|\imaginaryunit|2\imaginaryunit
\infty|-\infty|\infty - \infty|\infty x
-1|+1|--1|++x|-+x|1-1|x-1|x--1|x+-1|a-b-c|a+b+c|a-b+c|a+b c|a b+c
a*b|a \times b|a \cdot b|a \cdot -b|a/b|a \div b|a/b/c|a/b*c|a*b/c|a/b c|a b/c|a / 0|0/0|1/2|2/4|6 \div 3|2*3*4
2x|x2|2 3|x y|x y z|2xy|2 x y z|x \, y|x\:y\;z\quad w|a\!b|x \left y|\displaystyle x|x\limits y
(x)|((x))|(x)(y)|(x)y|(x)2|x(y)|2(y)|2(x)(y)|(a+b)(c+d)|(a+b)(c+d)(e+f)|(x)^2|(x)!|[x]|\{x\}|{x}|{{x}}|{x}{y}|{x} y
\left(x\right)|\left(x+1\right)^2|\left[x\right]|(x|x)|(x]|()|{}|{x|x}
x^2|x^{2}|x^{2x}|x^2 y|x^2^3|x^{2^3}|{x^2}^3|(x^2)^3|x^y!|x!^2|x^-1|x^{-1}|2^3|2^{-1}|0^0|x^\alpha|x^\frac12|x^(2)|x^ab
x^'|x^{'}|x^{''}|x^*|x^{*}|x^{**}|x^\prime|x^{\prime\prime}|x^\ast|x^{\ast\ast}|x^{\prime \prime}|(x)'|(x)''|x_1'|x_1''|x_{1}'''
x!|x!!|2!|(-1)!|5!|x! y|x y!|x!y!|x^2!|2^3!|x + y!|\frac{1}{2}!|0!
\frac12|\frac1x|\frac1\alpha|\frac x1|\frac{1}2|\frac{1}x|\frac{1}\alpha|\frac1{x}|\frac{x}{y}|\frac123|\frac12x|\frac12 x y|\frac{x}{y}z
\frac{x}{y}\frac{y}{x}|\frac{1}{0}|\frac{0}{0}|\frac{x+1}{y-1}|\dfrac12|\tfrac{1}{2}|\nicefrac{x}{y}|\frac{1}{\frac{1}{x}}|\frac{}{x}|\frac{x}|\frac
\frac{d}{dx} x|\frac{d}{dx} x^2|\frac{d}{dx}(x^2+1)|\frac{d x}{d y}|\frac{d}{d\alpha}\alpha|\frac{d^2}{dx^2} x|\frac{df}{dx}
\frac{\mathrm{d}}{\mathrm{d}x} x|\frac{\text{d}}{\text{d}x}\sin x|\frac{d}{dx}|\frac{d}{d x} f(x)|\frac{d}{dy} x y|\frac{x}{dx}
d|d x|dx|d(x)|d + 1|d^2|d d|d d x|2 d x|d x y|d_1|d_x|d/d|\sin d x|d\alpha|d 2
\binom12|\binom{n}{k}|\binom n k|\binom{n}2|\binom2{n}|\dbinom{5}{2}|\tbinom{x+1}{2}|\binom{-1}{3}|\binom1\alpha|\binom{n}\alpha
\sin x|\sin 0|\sin(x)|\sin{x}|\sin 2x|\sin x y|\sin x \cos y|\sin x + y|\sin \sin x|\sin|\sin^2 x|\sin^{-1} x|\sin^{-1}(1)|\sin^{x}(y)|\sin(x)^2
\sin^a b|\sin^-1 x|\cos^2 0|\cos^{-1} x|\tan^{-1} x|\csc^{-1} x|\sec^{-1} x|\cot^{-1} x|\tan^2 x|\csc^2 x|\sec^2 x|\cot^2 x|\sin(-x)|\cos(-x)
\cos x|\tan x|\csc x|\sec x|\cot x|\arcsin x|\arccos x|\arctan x|\arccsc x|\arcsec x|\arccot x|\arcsin 1|\arctan 1|\arccos 2
\sinh x|\cosh x|\tanh x|\arsinh x|\arcosh x|\artanh x|\sinh 0|\cosh 0|\sinh^2 x|\coth x|\sin\alpha|\sin \infty|\arctan \infty
\exp x|\exp(x)|\exp 0|\exp 1|\exp{x+1}|\exp \log x|\log x|\log(x)|\log 1|\log 0|\log_2 x|\log_{10} 100|\log_a b|\log_{a} b|\log_\alpha x|\log_1 x|\log_{2x} y
\ln x|\ln(x y)|\lg x|\lg 100|\ln \exp 1|\log_2 8|\log_ab c|\ln_2 x|\log_x x|\log^2 x|\log x^2|\log x!
\sqrt{x}|\sqrt{4}|\sqrt{8}|\sqrt[3]{x}|\sqrt[3]{8}|\sqrt x|\sqrt{-1}|\sqrt[n]{x}|\sqrt[0]{x}|\sqrt{x^2}|\sqrt{\sqrt{x}}|\sqrt{x}y|\sqrt{x}!
\lfloor x \rfloor|\lceil x \rceil|\lfloor 1.5 \rfloor|\lceil 1.5 \rceil|\lfloor -\frac12 \rfloor|\lfloor x|\lceil x \rfloor|\left\lfloor x \right\rfloor
\overline{x}|\overline{z+1}|\overline1|\overline{\imaginaryunit}|\overline x|\overline{\overline{x}}|\overline{2x}
\max(x)|\max(x,y)|\max(1,2,3)|\min(x, y, z)|\min(1,x)|\max x|\max()|\max(x,)|\min(x|\min(2, 1)|\max(\max(a,b),c)|\max(\infty, x)
f(x)|f(x,y)|f(x, y, z)|f(1)|f'(x)|f_1(x)|\alpha(x)|f(x)(y)|f(g(x))|f(x)!|f(x)^2|f(x) + 1|f()|f(x,)|\mathit{foo}(x)|2f(x)|f(x)g(x)|f(2x)|f(-x)
\int x dx|\int dx|\int d x|\int x d x|\int x \mathrm{d}x|\int x \text{d} x|\int x|\int x y dx|\int x y dy|\int x + y dx|\int (x+y) dx|\int 2 dx|\int \alpha d\alpha
\int_0^1 x dx|\int^1_0 x dx|\int_0^1 dx|\int^1_0 dx|\int_{0}^{1} x dx|\int_a^b x dx|\int_{-\infty}^\infty x dx|\int_0 x dx|\int^1 x dx|\int_0^1 x|\int_0^1 x dx + 1
\int \frac{dx}{x}|\int \frac{2 dx}{x}|\int_1^2 \frac{dx}{x}|\int^2_1 \frac{x dx}{y}|\int \frac{d x}{x^2+1}|\int \frac{\mathrm{d}t}{t}|\int \frac{x}{y} dx|\int_1 \frac{dx}{x}
\int \int x y dx dy|\int \int x dx dy|\int x^2 dx|\int \sin x dx|\int d dx|\int d^2 dx|\intop x dx|2 \int x dx|\int x dx dy|\int dx_1|\int x_1 dx_1|\int\limits_0^1 x dx
\sum_{k=1}^{3} k|\sum_{k=1}^3 k|\sum_{k = 1}^{10} k^2|\sum^{10}_{k = 1} k|\sum_{n=0}^{\infty} \frac{1}{n!}|\sum_{k=1}^n k x|\sum_{k=1}^n k + 1|\sum_{k}^n k
\sum_{k=a}^{b} c|\sum_{k=1}^{2} \sum_{j=1}^{2} j k|2 \sum_{k=1}^{2} k|\sum k|\sum_{k=x+1}^{3} k|\sum_{1=1}^3 k|\sum_k^3 k|\sum_{k=1}^k k|\sum_{i=1}^{n} i \sin i
\prod_{a = b}^{c} x|\prod_{k=1}^{3} k|\prod^{3}_{k=1} k|\prod_{k=1}^n \frac{1}{k}|\prod_{k=1}^{n} k + 1|\prod_{\alpha=1}^2 \alpha
\lim_{x \to 0} x|\lim_{x \to 0} \frac{\sin x}{x}|\lim_{x \rightarrow 3} a|\lim_{x \Rightarrow 3} a|\lim_{x \longrightarrow 3} a|\lim_{x \Longrightarrow 3} a
\lim_{x \to 0^+} x|\lim_{x \to 0^-} x|\lim_{x \to 0^{+}} x|\lim_{x \to 0^{-}} \frac1x|\lim_{x \to \infty} \frac1x|\lim_{x \to 0} x + 1|\lim_{x \to a^2} x|\lim x
\lim_{x} x|\lim_x x|\lim_{x \to 0^2} x|\lim_{x+1 \to 0} x|\lim_{x \to y+1^+} x|\lim\limits_{x \to 0} x|2\lim_{x \to 0} x y|\lim_{1 \to 0} x
x = y|x = 1|1 = 1|1 = 2|x \neq y|x \ne y|1 \ne 1|x < y|x \le y|x \leq y|x \leqslant y|x > y|x \ge y|x \geq y|x \geqslant y|1 < 2|1 > 2|x = y = z|x < y < z|= x|x =
x = y + 1|x^2 = 4|x + 1 < 2 x|\sin x = 0|x \not= y|f(x) = 1|\imaginaryunit < 1|x < \infty|(x = y)|2x = y z|x \lt y|x \le \sin y + 1
x \$|x #|\foo|\foo x|x \\ y|~|x~y|é|x é|x + é|x & y|x % y|"x"|x;y|x,y|\left|\right|\,|\, x|x \,| x |\sin \,|x \, + \, y|\quad|x \.|\.x|x \*y|\(x|x\=y|x \- y
x+|+|-|*x|x*|x**2|/x|x/|^2|x^|x_|_x|x^{|x_{|!|!x|\frac{x}{y|\sqrt{x|\sin(|f(|f(x|\int|\sum|\lim|\log_|\prod|\binom|\overline
"""

# (`SINGLE` is split at the bars)
BARS = [
    "|x|", "|-1|", "|1.5|", "|x+y|", "|x| |y|", "|x||y|", "||x||", r"\left|x\right|", "|x|^2",
    "|x|y", "|x", "|-x|", r"|\imaginaryunit|", "|x|y|", "|2x|!", "|x|+|y|", "(x|x)", "{x|x}",
    r"\langle x |", r"\langle x \rangle", r"|x \rangle", r"\langle x | y \rangle",
    r"\langle x+1 | 2 \rangle", r"| x \rangle \langle y |", r"\langle x | \langle y |",
    r"| x \rangle | y \rangle", r"| x \rangle^2", r"2 | x \rangle", r"\langle x | | y \rangle",
    r"\langle x y | z \rangle w",
]

MATRICES = [
    r"\begin{pmatrix}a & b \\x & y\end{pmatrix}",
    r"\begin{pmatrix}a & b \\x & y\\\end{pmatrix}",
    r"\begin{bmatrix}a & b \\x & y\end{bmatrix}",
    r"\left(\begin{matrix}a & b \\x & y\end{matrix}\right)",
    r"\left[\begin{matrix}a & b \\x & y\end{matrix}\right]",
    r"\left[\begin{array}{cc}a & b \\x & y\end{array}\right]",
    r"\left(\begin{array}{cc}a & b \\x & y\end{array}\right)",
    r"\left( { \begin{array}{cc}a & b \\x & y\end{array} } \right)",
    r"(\begin{matrix}1\end{matrix})", r"[\begin{matrix}1 & 2\end{matrix}]",
    r"[\begin{array}{c}1 \\ 2\end{array}]", r"(\begin{array}{}1\end{array})",
    r"\begin{pmatrix}1\end{bmatrix}", r"\begin{pmatrix}1", r"1\end{pmatrix}",
    r"\begin{pmatrix}\end{pmatrix}", r"\begin{pmatrix}1 & 2 \\ 3\end{pmatrix}",
    r"\begin{matrix}1\end{matrix}", r"\begin{array}{c}1\end{array}",
    r"\left(\begin{matrix}1\end{matrix}\right]", r"\left(\begin{matrix}1\end{matrix})",
    r"(\begin{matrix}1\end{matrix}\right)", r"[\begin{matrix}1\end{matrix})",
    r"{(\begin{matrix}1\end{matrix}})", r"({\begin{matrix}1\end{matrix}})",
    r"|\begin{matrix}a & b \\x & y\end{matrix}|",
    r"\left|\begin{matrix}a & b \\x & y\end{matrix}\right|",
    r"\left|\begin{array}{cc}1 & 2 \\3 & 4\end{array}\right|",
    r"\begin{vmatrix}a & b \\x & y\end{vmatrix}", r"\begin{vmatrix}1 & 2\end{vmatrix}",
    r"\begin{vmatrix}1\end{pmatrix}", r"\begin{vmatrix}x\end{vmatrix} + 1",
    r"\det(A)", r"\det \begin{pmatrix}1 & 2 \\3 & 4\end{pmatrix}",
    r"\det \left(\begin{matrix}x & 2 \\3 & y\end{matrix}\right)",
    r"\trace \begin{pmatrix}1 & 2 \\3 & 4\end{pmatrix}", r"\trace x",
    r"\trace(\begin{pmatrix}1 & 2 \\3 & 4\end{pmatrix} + \begin{pmatrix}x & 2 \\3 & 4\end{pmatrix})",
    r"\adjugate \begin{pmatrix}1 & 2 \\3 & 4\end{pmatrix}", r"\adjugate x",
    r"\adjugate(\begin{pmatrix}1 & 2 \\3 & 4\end{pmatrix} + \begin{pmatrix}1 & 0 \\0 & 1\end{pmatrix})",
    r"|\begin{pmatrix}1 & 2 \\3 & 4\end{pmatrix}|",
    r"\begin{pmatrix}\sin x & f(x)\end{pmatrix}", r"\begin{pmatrix}x + 1 & -y \\ 2x & x^2\end{pmatrix}",
    r"\begin{pmatrix} d x \end{pmatrix}",
]
M, N = r"\begin{pmatrix}1 & 2 \\3 & 4\end{pmatrix}", r"\begin{bmatrix}x & 0 \\0 & y\end{bmatrix}"
for op in ["{0} + {1}", "{0} - {1}", "{0} * {1}", r"{0} \cdot {1}", "{0} {1}", "{0} / {1}",
           "{0} / 2", "2 / {0}", "x {0}", "2 {0}", "2 * {0}", "{0} * x", "-{0}", "+{0}", "{0} + 1",
           "1 - {0}", "{0}'", "{0}''", "{0}'''", "({0})'", "({0})''", "{0}^T", "{0}^H", "{0}^{{T}}",
           "{0}^2", "{0}^{{-1}}", "{0}^{{'}}", "{0}^{{''}}", r"{0}^\prime", r"{0}^{{\prime\prime}}",
           r"{0}^\ast", r"{0}^{{\ast\ast}}", "{0}^{{*}}", "{0}^{{**}}", "({0} + {1})'",
           "({0} + {1})^T", "({0} * {1})^T", "({0} + {1})^{{**}}", "({0} + {1})^H", "{0}!",
           r"\frac{{{0}}}{{2}}", r"\frac{{{0}}}{{{1}}}", r"\sin {0}", "{0} = {1}", "{0}^x",
           r"\overline{{{0}}}", r"\det ({0} {1})", r"\det({0} * {1})", r"\trace ({0} * {1})"]:
    MATRICES.append(op.format(M, N))

ATOMS = ["x", "y", "a", "2", "10", r"\alpha", "x_1", "d", r"\infty", "1.5", r"\mathit{foo}", "f",
         "\\beta'", "x_{a}'"]
FORMS = ["{}+{}", "{}-{}", "{} {}", "{}*{}", "{}/{}", "({})", "{{{}}}", "-{}", "{}^{}", "{}^{{{}}}",
         r"\frac{{{}}}{{{}}}", r"\sin {}", r"\cos^2 {}", "f({})", "f({},{})", "({})({})", "{}!",
         "|{}|", r"\sqrt{{{}}}", r"\log_2 {}", r"\log {}", r"\int {} dx", r"\int_0^{} {} dx",
         r"\sum_{{n=1}}^{} {}", r"\lim_{{x \to {}}} {}", r"\max({}, {})", r"\binom{{{}}}{{{}}}",
         r"\frac{{d}}{{dx}} {}", r"\overline{{{}}}", r"\lfloor {} \rfloor", "x({})", "2({})",
         r"\langle {} | {} \rangle", r"\exp {}", "{} = {}", "{} < {}"]
PIECES = ["x", "y", "2", "+", "-", "(", ")", "{", "}", "^", "_", "|", "'", " ", "d", "!", ",", "=",
          r"\frac", r"\sin", r"\alpha", r"\int", r"\,", "*", "/", r"\log", r"\left", r"\right", "f"]


def random_form(rng, depth):
    if depth == 0:
        return rng.choice(ATOMS)
    form = rng.choice(FORMS[:-2] if depth < 2 else FORMS)
    n = form.replace("{{", "").replace("}}", "").count("{}")
    return form.format(*(random_form(rng, rng.randrange(depth)) for _ in range(n)))


def tree_text(t):
    """`repr` of a parse tree, with plain names"""
    if isinstance(t, lark.Token):
        return f"Token({t.type!r}, {str.__repr__(t)})"
    return f"Tree({str(t.data)!r}, [{', '.join(map(tree_text, t.children))}])"


def answer(v):
    if isinstance(v, lark.Tree):
        return ("Tree", str(v.data), *map(answer, v.children))
    if type(v) is tuple:
        return tuple(map(answer, v))
    try:
        return Codec().text(v)
    except Unencodable:
        return None


def main():
    warnings.simplefilter("ignore", sp.utilities.exceptions.SymPyDeprecationWarning)
    lines = [s for line in SINGLE.strip().split("\n") for s in line.split("|")] + BARS
    rng = random.Random(1)
    forms = [s for i in range(170) if len(s := random_form(rng, 2 + i % 2)) < 36]
    broken = ["".join(rng.choices(PIECES, k=rng.randrange(1, 8))) for _ in range(80)]
    texts = dict.fromkeys(lines + MATRICES + forms + broken)
    vectors, unwritten = [], []

    def add(op, s, fn, **params):
        v = vector(op, [s], fn, **params)
        if v["out"] == {"none": None}:
            unwritten.append(s)  # a name made of two unequal tokens
        elif len(str(v["out"])) <= MAX_ANSWER:
            vectors.append(v)

    def parse(evaluate, f):
        def run(s):
            with sp.evaluate(evaluate):
                return answer(f(s))
        return run

    # Lark is slow, so each text is parsed once for its three vectors.
    parser = latex_parser._lark_latex_parser.parser
    parse_text, parsed = parser.parse, {}

    def parse_once(s):
        if s not in parsed:
            try:
                parsed[s] = parse_text(s)
            except lark.LarkError as exc:
                parsed[s] = exc
        if isinstance(parsed[s], Exception):
            raise parsed[s]
        return parsed[s]

    parser.parse = parse_once

    for i, s in enumerate(texts):
        if i % 2 or len(s) < 12:
            add("tree", s, lambda s: tree_text(parse_once(s)))
        for evaluate in (True, False):
            add("parse", s, parse(evaluate, parse_latex_lark), evaluate=evaluate)
    for s in MATRICES:
        add("check", s, parse(True, lambda s: parse_latex(s, backend="lark")), evaluate=True)
    assert set(unwritten) <= {r"\mathit{x} + x", r"\mathit{x'} + x'"}, unwritten
    write("lark", vectors, __doc__.strip().split("\n\n")[0])


if __name__ == "__main__":
    main()
