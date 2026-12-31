"""Record what the parts of matplotlib answer: fonts, formulas, ticks, colours.

Run with a Python that has matplotlib 3.11.2:

    python oracle/gen_diff_matplotlib_parts.py

Writes oracle/diff/matplotlib_parts.json, which the unit tests of
crates/rsympy-matplotlib replay.
"""

import json
import logging
import pathlib
import random

import matplotlib
import numpy as np
from matplotlib import _mathtext, colormaps, colors, font_manager, ft2font, ticker, transforms

logging.getLogger("matplotlib").setLevel(logging.ERROR)
# (this machine's matplotlibrc may ask for another font)
matplotlib.rcdefaults()
OUT = pathlib.Path(__file__).resolve().parent / "diff/matplotlib_parts.json"
FLAGS = ft2font.LoadFlags.NO_HINTING
random.seed(3)

TEXTS = ["", " ", "x", "Ag", "a b", "1.0", "\u22120.25", "AV", " x ", "j", "fi", "office waffle", "T.", "f(x)",
         "Time (s)", "Magnitude (dB)", "Bode Plot (Magnitude)", "Frequency (rad/sec)", "To Ty We Yo", "\u03b1\u03b2",
         "\u00e9t\u00e9", "1e6", "0.0025", "[a, b]", "x**2 + sin(x)", "LT AV WA", "-10"]
FORMULAS = [
    r"$x$", r"$x^2$", r"$x_1$", r"$x_1^2$", r"$x^{y^{z^2}}$", r"$\frac{1}{2}$", r"$\frac{x + 1}{y^2 - 3}$", r"$\sqrt{x}$",
    r"$\sqrt{\frac{x}{y}}$", r"$\sqrt[3]{x + 1}$", r"$\sin{\left(x \right)}$", r"$\int\limits_{0}^{1} x\, dx$".replace(r"\limits", ""),
    r"$\sum_{n=1}^{\infty} \frac{1}{n^2}$", r"$\alpha + \beta = \gamma$", r"$\left(\frac{x}{2}\right)^{2}$", r"$a - b$",
    r"$-a$", r"$a = -b$", r"$\mathrm{abc}$", r"$\mathbf{x} \cdot \mathbf{y}$", r"$\mathbb{R}$", r"$\mathcal{L}\{f\}$",
    r"$\mathfrak{g}$", r"$\hat{x}$", r"$\widehat{xyz}$", r"$\vec{v}$", r"$\dot{x} + \ddot{x}$", r"$\bar{x}$",
    r"$\overline{x + y}$", r"$\underline{x}$", r"$\lim_{x \to 0} f(x)$", r"$\max_{x} g$", r"$x'$", r"$f''(x)$", r"$x'^2$",
    r"$\binom{n}{k}$", r"$\mathdefault{10^{3}}$", r"$\mathdefault{2\times10^{-1}}$", r"$\mathdefault{0}$",
    r"a $x$ b $y^2$", r"cost \$5 $x$", r"$\text{if } x > 0$", r"$\operatorname{atan}{\left(x \right)}$", r"$a, b; c$", r"$3.5x$",
    r"$x \leq y \neq z$", r"$\left[a, b\right]$", r"$\left\{x\right\}$", r"$\left|x\right|$", r"$\left\| x \right\|$",
    r"$\left\langle x \right\rangle$", r"$\left. x \right|$", r"$\left( a \middle| b \right)$", r"$\overset{a}{b}$",
    r"$\underset{a}{b}$", r"$\phantom{x} y$", r"$x \quad y \; z \! w$", r"$\hspace{1.5} x$", r"$\boldsymbol{x + \alpha}$",
    r"$\substack{a \\ b + c}$", r"$\prod_{i} a_i$", r"$\oint f$", r"$\int_0^1 f$", r"$\iint_D g$", r"$\partial_x u$", r"$\nabla f$",
    r"$\hbar \ell \Re$", r"$\Gamma(x) \Omega$", r"$A \rightarrow B$", r"$\mathtt{code}$", r"$\mathit{it1}$", r"$\mathsf{s}$",
    r"$\dfrac{a}{b}$", r"$\genfrac{[}{]}{0}{1}{a}{b}$", r"$e^{- x^{2}} \cos{\left(\omega t \right)}$", r"$x_{\mathrm{max}}$",
    r"$\log{\left(\sqrt{x^{2} + 1} + 1 \right)}$", r"$\sin^{2}{\left(x \right)}$", r"$AV_{T}To$", r"$\%\$\_$", r"$\mathring{A}$",
    r"$\sqrt{\sqrt{\sqrt{x}}}$", r"$\left(\frac{\frac{a}{b}}{\frac{c}{d}}\right)$", r"$\mathscr{F}$", r"$\infty$", r"$\cdots \ldots$",
    r"$|x| / |y|$", r"$[a] (b)$", r"$\tan x \ln y$", r"$x!$", r"$2 \cdot 3 \times 4 \pm 5$", r"$\rm{abc} d$", r"$\it x \rm y$",
    # not formulas
    r"$\foo$", r"$x", r"$$", r"$\frac{1}$", r"$x^2^3$", r"$\left( x$", r"$\sqrt$", r"${x$",
]


def path(p):
    points, codes = p
    return [[*map(float, xy), int(c)] for xy, c in zip(points, codes)]


def fonts():
    font = ft2font.FT2Font(font_manager.findfont("DejaVu Sans"))
    for size in (100, 10, 13.7):
        font.set_size(size, 72)
        for text in TEXTS:
            font.set_text(text, 0.0, flags=FLAGS)
            w, h = font.get_width_height()
            yield "text", [text, size], [w / 64, h / 64, font.get_descent() / 64, [float(i.x) for i in font._layout(text, FLAGS)]]
    font.set_size(100, 72)
    for c in "ag&\u00e9%\u222b":
        font.load_char(ord(c), flags=FLAGS)
        yield "outline", [c, 100], path(font.get_path())


def formulas():
    math = _mathtext.DejaVuSansFonts(font_manager.FontProperties(), FLAGS)
    parser = _mathtext.Parser()
    names = {}
    for size in (100, 12):
        for s in FORMULAS:
            try:
                v = _mathtext.ship(parser.parse(s, math, size, 72)).to_vector()
            except ValueError:
                yield "formula", [s, size], None
                continue
            glyphs = [[f.postscript_name, float(z), int(num), float(x), float(y)] for f, z, num, _, x, y in v.glyphs]
            yield "formula", [s, size], [float(v.width), float(v.height), float(v.depth), glyphs, [[*map(float, r)] for r in v.rects]]


def limits():
    out = [(0, 1), (-1, 1), (-0.05, 1.05), (-10.5, 10.5), (0, 1e6), (0, 1e-6), (1e5, 1e5 + 1), (1000, 1000.5), (-1e-9, 3e-9),
           (0.1, 0.10001), (3, 3), (0, 0), (-5, 25), (0, 360), (-1234.5, 98765.4), (1e10, 1.0001e10), (-3, -2.99), (0, 7), (99, 101)]
    for _ in range(150):
        a = random.uniform(-1, 1) * 10 ** random.randint(-8, 8)
        out.append((a, a + random.uniform(0.01, 3) * 10 ** random.randint(-6, 6)))
    return out


def ticks():
    for a, b in limits():
        for n in (3, 5, 9):
            loc = ticker.AutoLocator()
            loc._nbins = n
            values = loc.tick_values(a, b)
            f = ticker.ScalarFormatter()

            class Axis:
                def get_view_interval(self, a=a, b=b):
                    return a, b
            f.axis = Axis()
            yield "ticks", [a, b, n], [[*map(float, values)], f.format_ticks(values), f.get_offset()]
        yield "nonsingular", [a, b], [float(x) for x in transforms.nonsingular(a, b, expander=0.05)]
        n = random.randint(4, 8)
        loc = ticker.MaxNLocator(n + 1, min_n_ticks=1)
        yield "levels", [a, b, n], [*map(float, loc.tick_values(a, b))]


def logs():
    for i in range(120):
        a = 10 ** random.uniform(-6, 5)
        b = a * 10 ** random.choice([random.uniform(0.05, 1), random.uniform(1, 5), random.uniform(5, 20)])

        class Axis:
            def get_view_interval(self, a=a, b=b):
                return np.array([a, b])

            def get_minpos(self):
                return 1e-300

            def get_tick_space(self, n=2 + i % 9):
                return n

            def get_transform(self):
                return self

            base = 10
        for minor in (False, True):
            loc = ticker.LogLocator(10, subs=np.arange(2, 10) if minor else (1.0,))
            loc.set_axis(Axis())
            values = loc()
            f = ticker.LogFormatterSciNotation(10, labelOnlyBase=not minor)
            f.set_axis(Axis())
            f.set_locs(values)
            yield "log", [float(a), float(b), 2 + i % 9, minor], [[*map(float, values)], [f(v) for v in values]]


def colour():
    for name in ["red", "b", "g", "k", "w", "C0", "C13", "#abc", "#12345678", "#1f77b4", "0.5", "none", "None", "tab:orange", "tab:grey",
                 "Red", "lightgray", "nocolor", "1.5", "c", "m", "y", "#ab", "", "#12345g", "xkcd"]:
        try:
            answer = [*map(float, colors.to_rgba(name))]
        except ValueError:
            answer = None
        yield "colour", [name], answer
    for x in (0.0, 0.1, 0.5, 0.999, 1.0, -0.5, 1.5):
        for name in ("viridis", "jet"):
            yield "map", [name, x], [*map(float, colormaps[name](x))]


def main():
    rows = [{"kind": k, "args": a, "answer": r} for part in (fonts, formulas, ticks, logs, colour) for k, a, r in part()]
    with OUT.open("w") as f:
        f.write("[\n" + ",\n".join(json.dumps(r) for r in rows) + "\n]\n")
    print(len(rows), "rows")


if __name__ == "__main__":
    main()
