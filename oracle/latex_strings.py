"""LaTeX inputs for gen_diff_antlr.py and gen_diff_latex.py: formulas, wrong
formulas, and random damage to them."""

import random

GOOD = r"""
0
1
-3.14
(-7.13)(1.5)
1,234.56
x
2x
x^2
x^\frac{1}{2}
x^{3 + 1}
-c
a \cdot b
a / b
a \div b
a + b
a + b - a
a^2 + b^2 = c^2
(x + y) z
a'b+ab'
y''_1
y_1''
x_{a}
x_{b}
\alpha_{11}
h_\theta
h_{\theta}(x_0, x_1)
\left(x + y\right) z
\left( x + y\right ) z
\left[x + y\right] z
\{x + y\} z
1+1
0+1
1*2
0*1
1 \times 2
x = y
x \neq y
x < y
x > y
x \leq y
x \geq y
x \le y
x \ge y
a < b < c
a = b \le c \ne d
\lfloor x \rfloor
\lceil x \rceil
\langle x |
| x \rangle
\sin \theta
\sin(\theta)
\sin^{-1} a
\sin a \cos b
\sin \cos \theta
\sin(\cos \theta)
\sin^2 x
\sinh^{-1} x
\tan^{-2}(x)
\arcsin x
\arctan(x+1)
\arsinh x
\artanh(y)
\operatorname{arsinh} x
\csc x \sec y \cot z
\frac{a}{b}
\dfrac{a}{b}
\tfrac{a}{b}
\frac12
\frac12y
\frac1{x+1}
\frac{x}2
\frac{a + b}{c}
\frac{7}{3}
(\csc x)(\sec y)
\lim_{x \to 3} a
\lim_{x \rightarrow 3} a
\lim_{x \Rightarrow 3} a
\lim_{x \longrightarrow 3} a
\lim_{x \to 3^{+}} a
\lim_{x \to 3^{-}} a
\lim_{x \to 3^+} a
\lim_{\alpha \to \infty} \frac{1}{\alpha}
\infty
\frac{d}{dx} x
\frac{d}{dt} x
\frac{d x^2}{d x}
\frac{d(x+1)}{dx}
\frac{\partial f}{\partial x}
\frac{\partial}{\partial \theta} \sin \theta
f(x)
f(x, y)
f(x, y, z)
f'_1(x)
f_{1}''(x+y)
\theta(x)
\frac{d f(x)}{dx}
\frac{d\theta(x)}{dx}
x \ne y
|x|
||x||
|x||y|
||x||y||
\left|x + 1\right|
\lfloor x + 1 \rfloor!
\pi^{|xy|}
\int x dx
\int x d\theta
\int (x^2 - y)dx
\int x + a dx
\int da
\int_0^7 dx
\int\limits_{0}^{1} x dx
\int_a^b x dx
\int^b_a x dx
\int_{a}^b x dx
\int^{b}_a x dx
\int_{a}^{b} x dx
\int^{b}_{a} x dx
\int_{f(a)}^{f(b)} f(z) dz
\int (x+a)
\int a + b + c dx
\int \frac{dz}{z}
\int \frac{3 dz}{z}
\int \frac{1}{x} dx
\int \frac{1}{a} + \frac{1}{b} dx
\int \frac{3 \cdot d\theta}{\theta}
\int
\int x
\int dx
\int d x
\int xy dx dy
x_0
x_{1}
x_a
x_{b}
h_\theta
h_{\theta}
h_{\theta}(x_0, x_1)
x!
100!
\theta!
(x + 1)!
(x!)!
x!!!
5!7!
\sqrt{x}
\sqrt{x + b}
\sqrt[3]{\sin x}
\sqrt[y]{\sin x}
\overline{z}
\overline{\overline{z}}
\overline{x + y}
\overline{x} + \overline{y}
\mathit{x}
\mathit{test}
\mathit{TEST}
\mathit{HELLO world}
\sum_{k = 1}^{3} c
\sum_{k = 1}^3 c
\sum^{3}_{k = 1} c
\sum^3_{k = 1} c
\sum_{k = 1}^{10} k^2
\sum_{n = 0}^{\infty} \frac{1}{n!}
\prod_{a = b}^{c} x
\prod_{a = b}^c x
\prod^{c}_{a = b} x
\ln x
\ln xy
\log x
\log xy
\log_{2} x
\log_{a} x
\log_{11} x
\log_{a^2} x
\log_2 8
\lg x
\exp x
\exp(x+1)
\ln(x)^2
[x]
[a + b]
\frac{d}{dx} [x]
\binom{n}{k}
\tbinom{n}{k}
\dbinom{n}{k}
\binom{n}{0}
x^\binom{n}{k}
a \, b
a \: b
a \; b
a \quad b
a \qquad b
a \! b
\left(x\right)\negthinspace y
2 + \mathrm{d}x
x \mathrm{d}y
3x - 1
4^2 - 3 \cdot 2
2 - x - y
2 - (x - y)
x - 1
-(-x)
--x
+x
-+3
x^{-1}
x^-1
x^{y^z}
(x^y)^z
e^{i \pi}
\left.x^2\right|_{x=1}
x^2|_{x=1}
\int_0^1 x^2 dx|_{x=2}
\frac{x^3}{3}\Big|_0^3
\left. \frac{x^3}{3} \right|_{0}^{3}
x|^{b}_{a}
x|_{y}^{z}
(x+1)|_{x=2}
\alpha + \beta \gamma
\alpha\beta
\alpha '
\Gamma(x)
3 x y^2 z
2^{3x}
\sin x^2
\sin x y
\sin x + y
\sin 2x \cdot 3
\cos -x
1 x 2
2 x 3 x 4
a x b
3:4
\cos^2 x + \sin^2 x = 1
\log x^2 y
\sin{x}
\frac{\sin x}{\cos x}
\frac{dy}{dx}
\frac{d y}{d x}
\frac{dx}{x}
\frac{x}{dx}
\frac{d^2}{dx^2} x
\frac{\partial^2 f}{\partial x^2}
\sqrt[n+1]{x}
\cdot x
\frac{(2_a + x)}{1}
f_{a_b}
f_{a+b}(x)
R_{\alpha \beta}
\Delta x
\lim_{h \to 0} \frac{f(x+h) - f(x)}{h}
\left\{x\right\}
\left\lbrace x \right\rbrace
\left\{x + y\right\} z
\lbrace x \rbrace
\left\lfloor x \right\rfloor
\sqrt{\frac{a}{b}}
\sum_{i = 0}^{n} \sum_{j = 0}^{i} i j
\prod_{i = 1}^{n} (i + 1)
\int_{-\infty}^{\infty} e^{-x^2} dx
\langle \alpha |
|\psi_1 \rangle
|x + y \rangle
a_{12} b_{21}
x'
x''
\theta'
x_1'
\theta_1
x_{\frac{1}{2}}
x_{y^2}
x_{\sqrt{2}}
x_{x_1}
1.
.5
1,000
1,000,000.5
1,2
0.10
12.50
""".strip("\n").split("\n")

# what SymPy's tests call bad, and more
BAD = r"""
(
)
\frac{d}{dx}
(\frac{d}{dx})
\sqrt{}
\sqrt
\overline{}
\overline
{
}
\mathit{x + y}
\mathit{21}
\frac{2}{}
\frac{}{2}
\int
!
!0
_
^
|
||x|
()
((((((((((((((((()))))))))))))))))
-
\frac{d}{dx} + \frac{d}{dt}
f(x,,y)
f(x,y,
\sin^x
\cos^2
@
#
$
%
&
*
~
\
\text{hello}
\foo
1 + + 2
1 2
x y z =
a = = b
a \cdots b
$x$
f(x
(x
[x)
(x]
x)
{x}
\{x\}
\{x
\frac
\frac{1}
\frac1
\frac{1}{2
\sum_{k=1} k
\sum_{k}^{3} k
\sum^3 k
\sum
\prod x
\int_0 x dx
\int^1 x dx
\int_0^1
\lim x
\lim_{x} x
\lim_{x \to} x
\lim_{x \to 0}
\log_ x
\log
\sin
\sin()
\sin(
f()
f(
x_
x^
x^{
x_{}
x_{1
x^{}
x !y
\left(x
\left(x)
(x\right)
\right)
\binom{n}
\binom{n}{}
\langle x
x \rangle
|x \rangle y
\langle x | y \rangle
\lfloor x
\lceil x \rfloor
1..2
1.2.3
x + \
x + é
α + β
\alpha\
x ? y
a ; b
a & b
x \\ y
"x"
x =
= x
x <
< x
x \leq
\cdot
\times x
x \times
x \div
x /
/ x
:
x : : y
\frac{d}{d}
\frac{\partial}{\partial}
\frac{d}{dx}|_{x=1}
\frac{d}{dx}!
\frac{d}{dx}^2
\infty_1
'
''x
x_''
\left. x
x|_
x|_{x=1
\sqrt[]{x}
\sqrt[3{x}
\sqrt x
\sqrt[3]x
\overline x
\mathit
\mathit{}
\mathit{x
\exp
\ln^2
\Big( x \Big)
x \mid y
3 \% 4
\begin{matrix} a & b \end{matrix}
\left[\begin{matrix}a & b\\c & d\end{matrix}\right]
\dfrac{1}{2} \dfrac
a^b^c
x_1_2
x^2_1
x_1^2
\frac{a}{b}{c}
x,y
,
.
1,
d
dx
d x
\mathrm{d}x
\mathrm{x}
\operatorname{foo}(x)
\begin{pmatrix} a & b \end{bmatrix}
\begin{pmatrix} a & b
a & b \end{pmatrix}
\left(\begin{matrix}a\end{matrix})
\begin{bmatrix}1\end{bmatrix} + \begin{vmatrix}1
( { \begin{matrix} 1 \end{matrix} } ) + [\begin{array}{cc} 1 \end{array})
""".strip("\n").split("\n")

SPACE = ["", " ", "  x  ", "\n", " x\n+ y ", "x +\ty", "x \n\n = \r\n y", "a\u00a0b", "x +\\\n y"]

PIECES = list(r"xyzabd0129+-*/=<>()[]{}|_^!',.: ") + [
    r"\frac", r"\sin", r"\alpha", r"\left(", r"\right)", r"\sqrt", r"\int", r"\cdot",
    r"\partial", "dx", r"\to", r"\log", r"\sum", r"\lim", r"\infty", r"\le", "\\",
    r"\rangle", r"\langle", r"\,", r"\mathit{", r"\binom{", "}{", "é", "@", r"\overline{"]


def damaged(texts, n, seed, pieces=PIECES):
    """`n` of the texts with one to three random changes."""
    rng = random.Random(seed)
    out = []
    while len(out) < n:
        s = rng.choice(texts)
        for _ in range(rng.choice([1, 1, 2, 3])):
            i = rng.randrange(len(s) + 1)
            j = min(len(s), i + rng.randrange(1, 4))
            how = rng.randrange(5)
            if how == 0:
                s = s[:i] + s[j:]
            elif how == 1:
                s = s[:i] + rng.choice(pieces) + s[i:]
            elif how == 2:
                s = s[:i] + rng.choice(pieces) + s[j:]
            elif how == 3:
                s = s[:i]
            else:
                s = s[:i] + s[i:j] + s[i:]
        if s not in out:
            out.append(s)
    return out


STRINGS = list(dict.fromkeys(GOOD + BAD + SPACE))
