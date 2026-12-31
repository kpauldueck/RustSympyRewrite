"""Compares rsympy with SymPy on whole sessions of a homework program.

    cargo build --release -p rsympy --example ask
    PYTHONHASHSEED=0 SYMPY_GROUND_TYPES=python python oracle/homework.py SEED N [KIND ...]

`oracle/fuzz.py` compares single questions. Here one question leads to the
next, as in a program that reads what a student typed (as text or LaTeX, with
the mistakes students make), compares it with the expected answer, solves,
differentiates, integrates step by step, and prints it. Sessions, seeds and
the report are those of `oracle/fuzz_objects.py`.
"""

import re

import fuzz_objects
from fuzz import Problems
from lark import Token

# (SymPy keeps lark's tokens as the names of symbols, and `srepr` shows them)
Token.__repr__ = str.__repr__

READ = "TR = standard_transformations + (implicit_multiplication_application, convert_xor)"
PARSER = "from sympy.parsing.sympy_parser import parse_expr, standard_transformations, implicit_multiplication_application, convert_xor, convert_equals_signs"
LATEX = "from sympy.parsing.latex import parse_latex"
EQUIVALENT = '''def equivalent(a, b):
    first = simplify(a - b)
    if first == 0:
        return True
    if simplify(first) == 0:
        return True
    return expand(a) == expand(b)'''
ONE_SIDE = '''def one_side(r):
    if isinstance(r, Equality):
        return "==", r.lhs - r.rhs
    if r.rel_op in (">", ">="):
        return r.rel_op, r.lhs - r.rhs
    return {"<": ">", "<=": ">=", "!=": "!="}[r.rel_op], r.rhs - r.lhs'''
LOGS = '''class LogBase(Function):
    nargs = 2
    def _latex(self, printer, exp=None):
        text = r"\\log_{%s}\\left(%s\\right)" % (printer._print(self.args[1]), printer._print(self.args[0]))
        return text if exp is None else r"%s^{%s}" % (text, exp)'''
PRINTER = '''class KeyPrinter(LatexPrinter):
    def _print_log(self, e, exp=None):
        text = r"\\ln\\left(%s\\right)" % self._print(e.args[0])
        return text if exp is None else r"%s^{%s}" % (text, exp)'''


class Homework(Problems):
    # -- what is typed: pairs of text and LaTeX

    def k(self):
        return self.p("2", "3", "4", "5", "6", "7", "8", "9", "10", "12")

    def number(self):
        a, b = self.k(), self.k()
        return self.p((a, a), (a, a), (f"{a}/{b}", rf"\frac{{{a}}}{{{b}}}"), (f"0.{b}", f"0.{b}"), (f"{a}.5", f"{a}.5"), (f"sqrt({a})", rf"\sqrt{{{a}}}"), ("pi", r"\pi"), (f"-{a}", f"-{a}"), (f"{a}pi/{b}", rf"\frac{{{a}\pi}}{{{b}}}"))

    def line_(self, x="x"):
        a, b, s = self.k(), self.k(), self.p("+", "-")
        return self.p((f"{a}{x} {s} {b}", f"{a}{x} {s} {b}"), (f"{x} {s} {b}", f"{x} {s} {b}"), (f"{b} {s} {a}{x}", f"{b} {s} {a}{x}"), (f"-{x} {s} {b}", f"-{x} {s} {b}"))

    def quadratic(self, x="x"):
        a, b, s, t = self.k(), self.k(), self.p("+", "-"), self.p("+", "-")
        return self.p((f"{x}^2 {s} {a}{x} {t} {b}", f"{x}^{{2}} {s} {a}{x} {t} {b}"), (f"{a}{x}^2 {s} {b}{x}", f"{a}{x}^2 {s} {b}{x}"), (f"{x}^2 - {a}", f"{x}^{{2}} - {a}"), (f"{a}({x} {s} {b})^2 {t} {b}", f"{a}({x} {s} {b})^{{2}} {t} {b}"), (f"({x} {s} {a})({x} {t} {b})", f"({x} {s} {a})({x} {t} {b})"))

    def shape(self, x="x"):
        """A function of a course before calculus or in it."""
        a, b, n, s = self.k(), self.k(), self.p("2", "3", "4"), self.p("+", "-")
        (l, L), (m, M), (q, Q) = self.line_(x), self.line_(x), self.quadratic(x)
        f = self.p("sin", "cos", "tan", "sec", "csc", "cot")
        return self.p(
            (l, L), (q, Q), (q, Q), (f"({l})/({m})", rf"\frac{{{L}}}{{{M}}}"), (f"({q})/({m})", rf"\frac{{{Q}}}{{{M}}}"), (f"{a}/({m})", rf"\frac{{{a}}}{{{M}}}"),
            (f"sqrt({l})", rf"\sqrt{{{L}}}"), (f"({l})^{n}", f"({L})^{{{n}}}"), (f"{x}^{n} {s} {a}{x}", f"{x}^{{{n}}} {s} {a}{x}"), (f"{x}^(1/{n})", f"{x}^{{\\frac{{1}}{{{n}}}}}"),
            (f"{f}({x})", rf"\{f}({x})"), (f"{a}{f}({b}{x})", rf"{a}\{f}({b}{x})"), (f"{f}({l})", rf"\{f}\left({L}\right)"), (f"{f}^2({x})", rf"\{f}^{{2}}({x})"), (f"{f}({x})^2", rf"\{f}({x})^{{2}}"), (f"{a}sin({b}{x}) {s} {b}", rf"{a}\sin({b}{x}) {s} {b}"),
            (f"e^({a}{x})", f"e^{{{a}{x}}}"), (f"{a}*{b}^{x}", rf"{a} \cdot {b}^{{{x}}}"), (f"{a}e^(-{x})", f"{a}e^{{-{x}}}"), (f"{a}(1.0{b})^{x}", f"{a}(1.0{b})^{{{x}}}"),
            (f"ln({l})", rf"\ln({L})"), (f"ln({x})", rf"\ln {x}"), (f"log({x}, {a})", rf"\log_{{{a}}}({x})"), (f"ln({x}^{n})", rf"\ln({x}^{{{n}}})"), (f"{a}ln({x}) {s} ln({x} + {b})", rf"{a}\ln({x}) {s} \ln({x} + {b})"), (f"abs({l})", rf"\left|{L}\right|"))

    def rewritten(self, t):
        """The same answer in another form, or nearly the same."""
        k = self.k()
        return self.p(
            f"expand({t})", f"factor({t})", f"simplify({t})", f"together({t})", f"apart({t}, x)", f"({t}).rewrite(cos)", f"({t}).rewrite(exp)", f"trigsimp({t})", f"expand_trig({t})", f"expand_log({t}, force=True)", f"logcombine({t}, force=True)",
            f"radsimp({t})", f"powsimp({t})", f"cancel({t})", f"collect(expand({t}), x)", f"{t} + {k}", f"{k}*({t})/{k}", f"-({t})", f"({t}).evalf(4)", f"nsimplify({t})", f"({t}).subs(x, x + {k})", f"sqrt(({t})**2)", f"exp(log({t}))", f"{t}")

    def typo(self, t):
        if self.chance(.8):
            return t
        i = self.r.randrange(len(t) + 1)
        return self.p(
            t.replace(")", "", 1), t.replace("(", "", 1), t + ")", t + "+", t.replace("+", "++", 1), t.replace(" ", ""), t.replace("^", "**"), t.replace("sin(x)", "sinx"), t.replace("(x)", " x"), t.replace("sin", "Sin"), t.replace("x", "X"),
            t[:i] + t[i + 1:], t[:i] + self.p(*"x2.,=^*/()") + t[i:], t.replace("*", "×"), t.replace("sqrt(", "√("), f"y = {t}", f"f(x) = {t}", t.replace("^2", "²"), "", t.replace("-", "−"), t.replace("x", "x_1"), t + " + C", t.replace("ln", "log"), t.replace("sqrt", "sqr"))

    def read(self, pair, name, exact=False):
        """Lines that read a typed answer into `name`."""
        text, latex = pair
        if not exact:
            text, latex = self.typo(text), self.typo(latex)
        known = "{'e': E, 'ln': log, 'abs': Abs}"
        if not exact and self.chance(.35):
            return [LATEX, f"{name} = parse_latex({latex!r}, backend='lark')", name]
        more = self.p("", "", "", ", evaluate=False") if not exact else ""
        return [PARSER, READ, f"{name} = parse_expr({text!r}, local_dict={known}, transformations=TR{more})", name]

    def shown(self, name):
        return self.r.sample([
            f"latex({name})", f"latex({name}, ln_notation=True)", f"latex({name}, fold_short_frac=True)", f"latex({name}, mul_symbol='dot')", f"latex({name}, order='grlex')", f"str({name})", f"pretty({name})", f"srepr({name})", f"mathml({name})",
            f"{name}.free_symbols", f"{name}.has(Float)", f"count_ops({name})", f"list(preorder_traversal({name}))", f"{name}.is_polynomial()", f"{name}.is_rational_function(x)", f"{name}.args", f"N({name})", f"{name}.subs(x, 2)", f"{name}.atoms(Function)", f"{name}.func"], 3)

    # -- sessions

    def check(self):
        """A typed expression against the key."""
        key = self.shape()
        lines = self.read(key, "key", exact=True)
        if self.chance(.5):
            lines += self.read(key if self.chance(.7) else self.shape(), "typed")
        else:
            lines += [f"typed = {self.rewritten('key')}", "typed"]
        return [*lines, EQUIVALENT, "equivalent(typed, key)", *self.r.sample([
            "typed.equals(key)", "simplify(typed - key)", "simplify(typed/key)", "expand(typed - key)", "typed == key", "factor(typed) == typed", "expand(typed) == typed", "numer(together(typed))", "denom(together(typed))", "gcd(numer(typed), denom(typed))",
            "nsimplify(typed)", "nsimplify(typed, [pi, E])", "typed.xreplace({f: Rational(str(f)) for f in typed.atoms(Float)})", "[abs(N((typed - key).subs(x, v))) < 1e-9 for v in (Rational(1, 3), 2, 5)]", "checksol(typed - key, x, 1)", "trigsimp(typed - key)",
            "typed.as_numer_denom()", "typed.is_Add, typed.is_Mul, typed.is_Pow", "typed.as_coeff_Mul()", "factor_list(typed)", "Poly(typed, x).all_coeffs()", "degree(typed, x)", "continuous_domain(typed, x, S.Reals)", "singularities(typed, x)", "limit(typed, x, oo) == limit(key, x, oo)",
            "typed.is_real", "typed.as_ordered_terms()", "typed.as_ordered_factors()", "ratsimp(typed)", "typed.expand(force=True)", "typed.replace(lambda e: e.is_Float, lambda e: nsimplify(e))"], 5), *self.shown("typed")]

    def relation(self):
        """Equations and inequalities."""
        (a, A), (b, B) = self.p(self.line_, self.quadratic, self.shape)(), self.p(self.line_, self.number)()
        op = self.p("=", "=", "<", "<=", ">", ">=")
        if op == "=":
            lines = [PARSER, f"r = parse_expr({f'{a} = {b}'!r}, local_dict={{'e': E, 'ln': log, 'abs': Abs}}, transformations=standard_transformations + (implicit_multiplication_application, convert_xor, convert_equals_signs))"]
            if self.chance(.3):
                lines = [LATEX, f"r = parse_latex({f'{A} = {B}'!r}, backend='lark')"]
        else:
            tex = {"<=": r"\leq", ">=": r"\geq"}.get(op, op)
            lines = self.read((f"{a} {op} {b}", f"{A} {tex} {B}"), "r", exact=self.chance(.7))[:-1]
        solving = ["solve(r, x)", "solve(r)", "solveset(r, x, S.Reals)", "solveset(r, x)", "solveset(r, x, Interval(0, 10))", "solveset(r, x, Interval.Ropen(0, 2*pi))", "solve(r, x, dict=True)", "r.lhs - r.rhs", "r.subs(x, 2)", "r.reversed", "simplify(r)", "latex(r)", "r.canonical", "r.free_symbols", "Poly(r.lhs - r.rhs, x)", "roots(r.lhs - r.rhs, x)", "real_roots(r.lhs - r.rhs)", "nroots(r.lhs - r.rhs)", "nsolve(r, x, 1)", "[N(s) for s in solve(r, x)]", "[checksol(r, x, s) for s in solve(r, x)]"]
        if op != "=":
            solving += ["solve_univariate_inequality(r, x)", "solve_univariate_inequality(r, x, relational=False)", "reduce_inequalities(r, x)", "r.as_set()", "r.negated", "solveset(r, x, S.Reals).as_relational(x)", "And(r, x > 0).as_set()", "Or(r, x < -1)", "solveset(r, x, S.Reals).contains(3)", "solveset(r, x, S.Reals).complement(S.Reals)", "solveset(r, x, S.Reals).boundary"] * 2
        return [*lines, "r", ONE_SIDE, "one_side(r)", *self.r.sample(solving, 6)]

    def intervals(self):
        """An interval that was typed, against the exact one."""
        def end():
            return self.p("0", "1", "-2", "3", "pi/6", "5*pi/6", "pi/2", "2*pi", "sqrt(2)", "-sqrt(3)/2", "Rational(7, 3)", "asin(Rational(1, 3))", "acos(-Rational(1, 4))", "pi - asin(Rational(1, 3))", "atan(2)", "log(5)", "0.5", "E", "oo", "-oo")
        def one():
            a, b = end(), end()
            return f"Interval{self.p('', '', '.open', '.Lopen', '.Ropen')}({a}, {b})"
        lines = [f"A = {self.p(one(), f'Union({one()}, {one()})', f'Union({one()}, FiniteSet({end()}))')}", "A", f"B = {self.p(one(), f'Union({one()}, {one()})', f'Complement(S.Reals, FiniteSet({end()}))', 'S.Reals')}", "B"]
        return [*lines, *self.r.sample(["A == B", "A.is_subset(B)", "A.intersect(B)", "A.union(B)", "A - B", "A.symmetric_difference(B)", "A.measure", "A.as_relational(x)", "latex(A)", "A.contains(1)", "pi/4 in A", "A.boundary", "A.closure", "A.interior", "[N(e) for e in A.boundary]", "A.complement(S.Reals)", "A.inf, A.sup", "simplify(A)", "A.is_open, A.is_closed", "A.evalf()", "imageset(Lambda(x, 2*x + 1), A)", "A.args", "N(A.inf)", "A.start, A.end, A.left_open, A.right_open"], 7)]

    def graph(self):
        """What a program needs to draw a function and check a drawing."""
        lines = [*self.read(self.shape(), "f", exact=True)]
        k = self.k()
        return [*lines, *self.r.sample([
            "singularities(f, x)", "continuous_domain(f, x, S.Reals)", "function_range(f, x, S.Reals)", "function_range(f, x, Interval(1, 3))", "periodicity(f, x)", "limit(f, x, oo)", "limit(f, x, -oo)", "[limit(f, x, s, '+') for s in singularities(f, x)]" if self.chance(.3) else "limit(f, x, 0, '+')",
            "f.subs(x, 0)", "solve(f, x)", "solveset(f, x, S.Reals)", "real_roots(numer(together(f)))", "[f.subs(x, Integer(n)) for n in range(-3, 4)]", "[N(f.subs(x, Rational(n, 2)), 6) for n in range(1, 6)]", f"solve(Eq(y, f), x)", "simplify(f.subs(x, -x) - f)", "simplify(f.subs(x, -x) + f)",
            "stationary_points(f, x)", "maximum(f, x, Interval(1, 2))", "minimum(f, x, Interval(1, 2))", "is_increasing(f, Interval(1, 2), x)", "is_monotonic(f, Interval(1, 2), x)", "is_convex(f, x, domain=Interval(1, 2))", f"f.subs(x, x + {k}) - f", f"simplify((f.subs(x, x + h) - f)/h)", "apart(f, x)", "div(numer(together(f)), denom(together(f)), x)", "lambdify(x, f)(2.5)", "Poly(f, x).nroots()", "f.as_poly(x)", "[f.subs(x, v).evalf() for v in (0.1, 0.25, 1.5)]", "interpolate([(0, 1), (1, 3), (2, 7)], x)"], 7)]

    def derivative(self):
        lines = [*self.read(self.shape(), "f", exact=True), "d = diff(f, x)", "d"]
        a = self.p("0", "1", "2", "pi/4", "a")
        return [*lines, *self.r.sample([
            "simplify(d)", "factor(d)", "together(d)", "expand(d)", "diff(f, x, 2)", "simplify(diff(f, x, 2))", "solve(d, x)", "solveset(d, x, S.Reals)", f"d.subs(x, {a})", f"f.subs(x, {a}) + d.subs(x, {a})*(x - {a})", f"limit((f.subs(x, {a} + h) - f.subs(x, {a}))/h, h, 0)", "limit((f.subs(x, x + h) - f)/h, h, 0)",
            "Derivative(f, x)", "latex(Derivative(f, x))", "Derivative(f, x).doit()", "solve_univariate_inequality(d > 0, x, relational=False)", "solveset(d > 0, x, S.Reals)", "idiff(x**2 + y**2 + f - 9, y, x)", "idiff(x*y + f, y, x)", "series(f, x, 1, 3)", "f.diff(x).equals(d)", "d.as_numer_denom()", "nsolve(d, x, 0.5)", "[(c, f.subs(x, c), diff(f, x, 2).subs(x, c)) for c in solve(d, x)]", "f.as_leading_term(x)", "sqrt(1 + d**2)", "simplify(d/f)", "diff(f*exp(x), x)", "diff(f.subs(x, t**2), t)", "N(d.subs(x, 1.5))"], 7), *self.shown("d")[:1]]

    def integral(self):
        lines = [*self.read(self.shape(), "f", exact=True)]
        a, b = self.p("0", "1", "-1", "pi/6"), self.p("2", "3", "pi", "oo", "E")
        steps = "from sympy.integrals.manualintegrate import integral_steps, manualintegrate"
        return [*lines, steps, "F = integrate(f, x)", "F", EQUIVALENT, "equivalent(diff(F, x), f)", *self.r.sample([
            "integral_steps(f, x)", "integral_steps(f, x)", "integral_steps(f, x).eval()", "manualintegrate(f, x)", "Integral(f, x)", "latex(Integral(f, x))", f"Integral(f, (x, {a}, {b}))", f"integrate(f, (x, {a}, {b}))", f"N(Integral(f, (x, {a}, 2)))", f"F.subs(x, {b}) - F.subs(x, {a})", f"simplify(F.subs(x, 2) - F.subs(x, {a}))", f"Integral(f, (x, 0, 2)).as_sum(4, '{self.p('left', 'right', 'midpoint', 'trapezoid')}')", "simplify(F)", "expand(F)", "Integral(f, x).doit()", "integrate(f**2*pi, (x, 0, 1))", "integrate(f - x, (x, 0, 1))", "integrate(x*f, x)", "Integral(f, (x, 0, 1)).evalf(8)", "manualintegrate(f, x) - F", "F + Symbol('C')", "diff(F, x)", "simplify(diff(F, x) - f)", "dsolve(Eq(Function('y')(x).diff(x), f))", "Integral(f, x).transform(2*x, u)" if self.chance(.2) else "integrate(f, (x, 1, t))"], 6), *self.shown("F")[:1]]

    def identity(self):
        """The steps of the proof of a trigonometric identity."""
        lhs, rhs = self.p(
            ("sin(x)**2 + cos(x)**2", "1"), ("tan(x)*cos(x)", "sin(x)"), ("(1 - cos(x)**2)/sin(x)", "sin(x)"), ("sec(x) - cos(x)", "sin(x)*tan(x)"), ("sin(2*x)/(1 + cos(2*x))", "tan(x)"), ("(sin(x) + cos(x))**2", "1 + sin(2*x)"), ("cos(x)**4 - sin(x)**4", "cos(2*x)"), ("csc(x)**2 - cot(x)**2", "1"), ("1/(1 - sin(x)) + 1/(1 + sin(x))", "2*sec(x)**2"),
            ("sin(x + y)*sin(x - y)", "sin(x)**2 - sin(y)**2"), ("(1 + tan(x)**2)*cos(x)**2", "1"), ("sin(3*x)", "3*sin(x) - 4*sin(x)**3"), ("tan(x) + cot(x)", "sec(x)*csc(x)"), ("cos(x)/(1 - sin(x))", "sec(x) + tan(x)"), ("(1 - cos(2*x))/2", "sin(x)**2"), ("tan(x/2)", "(1 - cos(x))/sin(x)"), ("cos(x - pi/2)", "sin(x)"), ("sin(x)/csc(x)", "1 - cos(x)**2"))
        if self.chance(.3):
            rhs = f"{rhs} + {self.p('1', 'sin(x)', '-cos(x)', '1/2')}"
        rules = "from sympy.simplify.fu import TR0, TR1, TR2, TR2i, TR3, TR5, TR6, TR7, TR8, TR9, TR10, TR10i, TR11, TR12, TR13, TR14, TR15, TR16, TR22, fu"
        return [f"L = {lhs}", f"R = {rhs}", rules, EQUIVALENT, "equivalent(L, R)", *self.r.sample([
            "simplify(L)", "trigsimp(L)", "trigsimp(L - R)", "fu(L)", "expand_trig(L)", "expand(L)", "L.rewrite(cos)", "L.rewrite(sin)", "L.rewrite(exp)", "L.rewrite(tan)", "simplify(L - R)", "L.equals(R)", "together(L)", "cancel(L)", "trigsimp(L, method='fu')", "trigsimp(L, method='groebner')", "factor(L - R)", "[N((L - R).subs({x: v, y: Rational(1, 3)})) for v in (Rational(1, 2), 2)]",
            *(f"{t}(L)" for t in "TR0 TR1 TR2 TR2i TR3 TR5 TR6 TR7 TR8 TR9 TR10 TR10i TR11 TR12 TR14 TR15 TR16 TR22".split()), "solveset(Eq(L, 1), x, Interval(0, 2*pi))", "solve(Eq(L, R), x)", "solveset(L - Rational(1, 2), x, Interval.Ropen(0, 2*pi))", "solve(L - 1, x)", "latex(Eq(L, R))"], 9)]

    def matrix(self):
        n = self.p(2, 2, 2, 3)
        e = lambda: self.p(*map(str, range(-6, 10)), "1/2", "-3/4", "0", "1", "x", "sqrt(2)", "0.5")
        rows = lambda m, f: "[" + ", ".join("[" + ", ".join(f"S({f()!r})" for _ in range(m)) + "]" for _ in range(n)) + "]"
        whole = lambda: str(self.r.randint(-5, 9))
        cell = self.p(whole, whole, e)
        lines = [f"M = Matrix({rows(n, cell)})", f"A = Matrix({rows(n, whole)})", f"v = Matrix([{', '.join(whole() for _ in range(n))}])"]
        return [*lines, "M", *self.r.sample([
            "M.det()", "M.det() != 0", "M.inv()", "M*A", "A*M - M*A", "M.T", "M*v", "M**2", "M**3*v", "M.rref()", "M.rank()", "M.eigenvals()", "M.eigenvects()", "A.eigenvals()", "M.charpoly(x)", "M.charpoly(x).as_expr()", "M.nullspace()", "M.columnspace()", "M.trace()", "M.adjugate()", "M.cofactor_matrix()", "M.LUsolve(v)", "M.solve(v)", "M.applyfunc(nsimplify)", "M.diagonalize()", "M.is_diagonalizable()", "M.inv()*M", "simplify(M.inv()*M)", "latex(M)", "latex(M.inv())", "M == M.T", "M.row_join(v).rref()", "linsolve((M, v), x, y, z)" if n == 3 else "linsolve((M, v), x, y)", "M.norm()", "v.dot(v)", "v.norm()", "M.is_symmetric()", "M.evalf(4)", "(M - x*eye(%d)).det()" % n, "solve(M*Matrix(symbols('p:%d')) - v)" % n, "M.minor(0, 0)", "M.tolist()", "M.is_invertible()" if self.chance(.1) else "M.echelon_form()", "A.inv_mod(7)", "M.QRdecomposition()" if self.chance(.3) else "A.LUdecomposition()", "M.exp()" if self.chance(.1) else "M.copy()", "M.shape", "v.cross(v)" if n == 3 else "v.T*v"], 8)]

    def quantity(self):
        """An answer with a unit against the key."""
        unit = lambda: self.p("meter/second", "kilometer/hour", "meter/second**2", "newton", "kilogram*meter/second**2", "joule", "newton*meter", "watt", "joule/second", "hertz", "1/second", "kilometer", "centimeter", "gram", "hour", "minute", "mile/hour", "foot", "pascal", "coulomb", "volt", "ohm", "ampere*second", "kilo*watt*hour", "degree", "liter", "kelvin")
        val = lambda: self.p(self.k(), f"{self.k()}.{self.k()}", f"Rational({self.k()}, {self.k()})", "Float('9.8')", f"{self.k()}*10**{self.p(-3, 2, 4)}")
        head = "from sympy.physics.units import *"
        dims = "from sympy.physics.units.systems import SI"
        return [head, dims, f"a = {val()}*{unit()}", f"b = {val()}*{unit()}", *self.r.sample([
            f"convert_to(a, {unit()})", f"convert_to(a, {unit()})", "convert_to(a, [meter, kilogram, second])", "convert_to(a, [kilogram, meter, second, ampere])", "convert_to(a/b, 1)", "convert_to(a - b, meter)", "simplify(a/b)", "a*b", "a + b", "SI.get_dimensional_expr(a)", "SI._collect_factor_and_dimension(a)", "SI.get_dimension_system().equivalent_dims(SI._collect_factor_and_dimension(a)[1], SI._collect_factor_and_dimension(b)[1])", "SI.get_dimension_system().get_dimensional_dependencies(SI._collect_factor_and_dimension(a)[1])",
            "latex(a)", "a.as_coeff_Mul()", "a.atoms(Quantity)", "a.subs({meter: 1, second: 1, kilogram: 1})", "N(convert_to(a, [meter, kilogram, second]))", "quantity_simplify(a)", "quantity_simplify(a*b)", "a == b", "a.free_symbols", "str(a)", "pretty(b)", "[q.scale_factor for q in ordered(a.atoms(Quantity))]", "[q.abbrev for q in ordered(a.atoms(Quantity))]", "convert_to(a, b.as_coeff_Mul()[1])", "convert_to(b, joule).n(3)"], 7), "v0, a0 = symbols('v_0 a_0')", self.p("solve(Eq(v0*t + a0*t**2/2, 10), t)", "solve([Eq(x, v0 + a0*t), Eq(y, v0*t + a0*t**2/2)], [v0, a0], dict=True)", "nsolve(4.9*t**2 - 12*t - 3, t, 3)", "sqrt((3*meter)**2 + (4*meter)**2)", "atan2(4, 3)*180/pi", "N(atan2(4, 3)*180/pi, 3)", "N(deg(atan(Rational(3, 4))), 4)", "rad(30)", "round(Float('3.14159'), 2)")]

    def sequence(self):
        a, b, r = self.k(), self.k(), self.p("Rational(1, 2)", "2", "3", "-Rational(2, 3)", "1.05")
        t = self.p(f"{a} + {b}*(n - 1)", f"{a}*({r})**(n - 1)", f"{a}*({r})**n", "1/n", "(-1)**n/n**2", f"n**2 + {a}", "n/(n + 1)", "1/(n*(n + 1))", "factorial(n)", f"({a}*n + 1)/({b}*n - 1)", "2**n/factorial(n)", "binomial(5, n)*x**n")
        return [f"s = {t}", *self.r.sample([
            "[s.subs(n, i) for i in range(1, 6)]", "summation(s, (n, 1, 10))", "summation(s, (n, 1, k))", "simplify(summation(s, (n, 1, k)))", "summation(s, (n, 1, oo))", "Sum(s, (n, 1, oo))", "Sum(s, (n, 1, oo)).is_convergent()", "latex(Sum(s, (n, 1, oo)))", "limit(s, n, oo)", "simplify(s.subs(n, n + 1)/s)", "simplify(s.subs(n, n + 1) - s)", "Sum(s, (n, 1, 5)).doit()", "N(Sum(s, (n, 1, 20)).doit())", "product(s, (n, 1, 4))", "solve(Eq(s, 20), n)", "Sum(s, (n, 1, 4)).expand()", "limit(abs(simplify(s.subs(n, n + 1)/s)), n, oo)", "sequence(s, (n, 1, 5))[:]", "combsimp(s.subs(n, n + 1)/s)", "s.subs(n, 3)", "nsimplify(s)"], 6),
            f"rsolve(Function('y')(n + 1) - {self.p('2', '3', 'Rational(1, 2)')}*Function('y')(n) - {self.k()}, Function('y')(n), {{Function('y')(0): {self.k()}}})" if self.chance(.5) else f"rsolve(Function('y')(n + 2) - {self.p('5', '3')}*Function('y')(n + 1) + {self.p('6', '2')}*Function('y')(n), Function('y')(n))"]

    def figure(self):
        i = lambda: self.p(*map(str, range(-6, 9)), "Rational(1, 2)", "sqrt(3)")
        pt = lambda: f"Point({i()}, {i()})"
        lines = [f"P = {pt()}", f"Q = {pt()}", f"K = {pt()}", "T = Triangle(P, Q, K)", "T", f"C = Circle(P, {self.k()})", "l = Line(P, Q)"]
        return [*lines, *self.r.sample([
            "P.distance(Q)", "P.midpoint(Q)", "l.slope", "l.equation()", "l.perpendicular_line(K)", "l.parallel_line(K).equation()", "l.perpendicular_segment(K)", "l.intersection(C)", "C.intersection(Segment(P, Q))", "T.area", "T.perimeter", "T.angles", "[N(deg(T.angles[p]), 4) for p in T.vertices]", "T.circumcenter", "T.incenter", "T.orthocenter", "T.centroid", "T.medians", "T.altitudes", "T.is_right()", "T.is_isosceles()", "T.is_similar(Triangle(Point(0, 0), Point(3, 0), Point(0, 4)))",
            "P.rotate(pi/2)", "P.rotate(pi/3, Q)", "P.reflect(Line(Point(0, 0), Point(1, 1)))", "T.reflect(l)", "T.scale(2, 2)", "T.translate(1, -2)", "P.translate(2, 3) == Q", "C.tangent_lines(K)", "C.equation()", "Line(P, Q).angle_between(Line(P, K))", "l.is_parallel(Line(K, P))", "l.is_perpendicular(Line(K, P))", "Point.is_collinear(P, Q, K)", "Segment(P, Q).perpendicular_bisector()", "T.sides", "[s.length for s in T.sides]", "Polygon(P, Q, K) == Polygon(Q, K, P)", "T.circumcircle", "T.encloses_point(Point(1, 1))", "Segment(P, Q).length", "l.distance(K)", "T.bisectors()", "Ray(P, Q).contains(K)"], 7)]

    def chance_(self):
        """Counting and probability."""
        d = self.p("Die('D', 6)", "Coin('D')", "Binomial('D', 5, Rational(1, 3))", "FiniteRV('D', {1: Rational(1, 6), 2: Rational(1, 3), 5: Rational(1, 2)})", "Die('D', 20)", "Hypergeometric('D', 10, 4, 3)", "Bernoulli('D', Rational(2, 5))", "Normal('D', 0, 1)", "Normal('D', 70, 5)", "Uniform('D', 0, 4)", "Exponential('D', 2)", "Poisson('D', 3)", "Geometric('D', Rational(1, 4))")
        names = "from sympy.stats import *"
        return [names, f"D = {d}", *self.r.sample(["P(D > 2)", "P(Eq(D, 3))", "E(D)", "variance(D)", "std(D)", "density(D)", "P(D > 2, D > 1)", "E(D**2)", "P((D > 1) & (D < 4))", "N(P(D > 1))", "E(2*D + 1)", "cdf(D)", "median(D)", "P(D < 3) + P(D >= 3)", "where(D > 2)", "density(D)(3)"], 5), *self.r.sample(["binomial(10, 3)", "factorial(6)", "ff(8, 3)", "binomial(5, 2)*binomial(4, 1)/binomial(9, 3)", "N(binomial(52, 5))", "Rational(3, 4)*Rational(2, 5)", "nC(5, 2)", "nP(5, 2)", "binomial(n, 2).expand(func=True)"], 2)]

    def printed(self):
        """A program's own printer and its own function."""
        lines = [*self.read(self.shape(), "f", exact=True)]
        return ["from sympy.printing.latex import LatexPrinter", LOGS, PRINTER, *lines, "KeyPrinter().doprint(f)", "g = f.replace(log, lambda a: LogBase(a, 10))", "g", "latex(g)", "KeyPrinter({'fold_short_frac': True}).doprint(diff(f, x))",
                *self.r.sample(["KeyPrinter().doprint(LogBase(x, 2)**2)", "LogBase(x, 2) + f", "LogBase(8, 2).args", "LogBase(x, 3).subs(x, 9)", "g.has(LogBase)", "g.replace(LogBase, lambda a, b: log(a)/log(b)) - f", "latex(Mul(3, f, evaluate=False))", "latex(Add(x, x, evaluate=False))", "latex(UnevaluatedExpr(f)*2)", "latex(Rational(3, 4)*f)", "latex(-f)", "latex(1/f)", "latex(sqrt(f))", "latex(f**2)", "latex(Eq(y, f))", "latex(f, inv_trig_style='power')", "latex(asin(x), inv_trig_style='power')", "latex([f, x])", "latex({x: f})", "latex(f, mode='inline')", "latex(3.50*f)", "latex(f, symbol_names={x: 'X'})", "latex(f, imaginary_unit='j')", "latex(f, decimal_separator='comma')", "latex(1.5*f, min=-3, max=3)", "latex(f, long_frac_ratio=2)", "latex(f, root_notation=False)", "latex(f, parenthesize_super=False)", "latex(f, full_prec=True)"], 6)]

    def unevaluated(self):
        """The form of what was typed, before SymPy changes it."""
        a, b, k = self.k(), self.k(), self.r.choice([8, 12, 18, 20, 45, 50, 72, 98])
        t = self.p(f"sqrt({k})", f"{a}*sqrt({b})", f"{a}/{b}", f"{a}/sqrt({b})", f"sqrt({k})/{a}", f"({a} + {b})*x", f"x*x", f"{a}*x + {b}*x", f"x**2*x**{a}", f"(x + {a})*(x + {a})", f"{a}*{b}", f"2*sin(x)*cos(x)", f"{a}*pi/{b}", f"-({a} - x)", f"{a}*x/{a}", f"sqrt({a})*sqrt({b})", f"1/(1 + sqrt({b}))", f"{a}**2*x", f"log({k})", f"x/{a} + x/{b}")
        return [PARSER, f"u = {self.p(f'sympify({t!r}, evaluate=False)', f'parse_expr({t!r}, evaluate=False)')}", "u", *self.r.sample(["srepr(u)", "latex(u)", "str(u)", "u.args", "u.doit()", "u.is_Mul, u.is_Add, u.is_Pow", "u == u.doit()", "simplify(u)", "radsimp(u)", "list(preorder_traversal(u))", "u.as_ordered_factors()", "u.as_ordered_terms()", "N(u)", "u.func(*u.args)", "sqrtdenest(u)", "u.count_ops()", "[a for a in ordered(u.atoms(Pow))]", "u.has(Pow)", "u.subs(x, 2)", "expand(u)", "u.as_numer_denom()", "pretty(u)", "nsimplify(u)", "hash(u) == hash(u.doit())", "u.replace(lambda e: e.is_Pow, lambda e: e.doit())"], 7)]


    def latex_(self):
        """LaTeX as a math field writes it, and as students do."""
        k, (l, L), (q, Q), (m, M) = self.k, self.line_(), self.quadratic(), self.shape()
        f = self.p("sin", "cos", "tan", "ln", "log", "sec", "arcsin", "arctan", "sinh", "exp")
        t = self.p(
            rf"\{f} {k()}x", rf"\{f}^{{2}}x", rf"\{f}^2({L})", rf"\{f}\left(\frac{{\pi}}{{{k()}}}\right)", rf"\{f}\frac{{x}}{{{k()}}}", rf"{k()}\{f}\left({L}\right)+{k()}", rf"\{f}^{{-1}}(x)", rf"\{f} x \cdot x", rf"x\{f} x",
            rf"\frac{{{Q}}}{{{L}}}", rf"\dfrac{{{L}}}{{{k()}}}", rf"\frac{{{k()}}}{{x}} + \frac{{{k()}}}{{x + {k()}}}", rf"\frac{k()}{{{k()}}}", rf"\frac12 x", rf"\frac{{\frac{{1}}{{x}}}}{{{L}}}", rf"\frac{{{M}}}{{x}}",
            rf"\sqrt{{{Q}}}", rf"\sqrt[3]{{{L}}}", rf"\sqrt{{x}} \cdot \sqrt{{{k()}}}", rf"{k()}\sqrt{{{k()}}}", rf"\sqrt {k()}",
            rf"\left({L}\right)\left({Q}\right)", rf"({L})({L})", rf"x({L})", rf"{k()}({L})", rf"\left({L}\right)^{{{k()}}}", rf"({L})^2({L})", rf"-({L})", rf"\left|{L}\right|", rf"|{L}|", rf"|x|^2",
            rf"{k()} \times {k()}", rf"{k()} \cdot 10^{{{k()}}}", rf"{k()} \div {k()}", rf"x^{k()}", rf"x^{{-{k()}}}", rf"x^{{{k()}x}}", rf"x^{k()}y^{k()}", rf"{k()}xy", rf"2^{{x+1}}", rf"e^{{{L}}}", rf"e^x", rf"{k()}e^{{-0.{k()}t}}", rf"x_1 + x_2", rf"x_{{1}}^{{2}}", rf"v_0 t + \frac{{1}}{{2}} a t^2", rf"a_{{n}} = {k()}n",
            rf"\log_{{{k()}}}(x)", rf"\log_{k()} x", rf"\log_{{{k()}}}\left({L}\right)", rf"\ln\left|x\right|", rf"\ln x^2", rf"\ln({L}) - \ln(x)",
            rf"\int {k()}x dx", rf"\int_{{0}}^{{{k()}}} x^{{2}} dx", rf"\int {Q} \, dx", rf"\int \frac{{1}}{{x}} dx", rf"\int_0^1 \left({L}\right) dx", rf"\frac{{d}}{{dx}} {Q}", rf"\frac{{d}}{{dx}}\left({Q}\right)", rf"\frac{{dy}}{{dx}}",
            rf"\lim_{{x \to {k()}}} {L}", rf"\lim_{{x \to \infty}} \frac{{1}}{{x}}", rf"\lim_{{x \to 0^+}} \frac{{1}}{{x}}", rf"\sum_{{n=1}}^{{{k()}}} n^{{2}}", rf"\sum_{{k = 0}}^{{\infty}} \frac{{1}}{{k!}}", rf"\prod_{{i=1}}^{{4}} i", rf"{k()}!", rf"\binom{{{k()}}}{{2}}",
            rf"{L} = {k()}", rf"y = {Q}", rf"{L} \leq {k()}", rf"{L} \ge {k()}", rf"{L} < {k()}", rf"{L} \neq {k()}", rf"{L} \lt {k()}", rf"\begin{{pmatrix}} 1 & {k()} \\ x & {k()} \end{{pmatrix}}", rf"\begin{{bmatrix}} {k()} \\ {k()} \end{{bmatrix}}", rf"\theta + \alpha", rf"\sin\theta", rf"\sin^2\theta + \cos^2\theta", rf"\pi r^2", rf"\infty", rf"{k()}i + {k()}", rf"\overline{{z}}", rf"\lfloor x \rfloor", rf"{k()}\%", rf"{k()}{{,}}000", rf"x \in [0, 1]", rf"f(x)", rf"f'(x)", rf"30^{{\circ}}", rf"\text{{no solution}}", rf"{Q}{{}}", rf"{{{L}}}", rf"\cos(x)\sin(x)", rf"{k()}\sin x\cos x", rf"PICONST {k()}", rf"{k()}00e^{{\\ln(0.{k()})t}}", rf"\\ln\\sqrt{{x}}^2", rf"\\overline{{AB}}", rf"\\Delta x", rf"\\vec{{v}}", rf"\\frac{{\\Delta y}}{{\\Delta x}}", rf"e^{{\\ln {k()} x}}", rf"\{f}(PICONST x)", M)
        lines = [LATEX, f"t = parse_latex({self.typo(t)!r}, backend='lark')", "t"]
        return [*lines, *self.r.sample(["latex(t)", "str(t)", "srepr(t)", "t.free_symbols", "t.doit()", "simplify(t)", "t.subs(Symbol('PICONST'), pi)", "t.subs(Symbol('e'), E)", "t.subs({s: Symbol(s.name.replace('_{', '_').replace('}', '')) for s in t.free_symbols})", "t.evalf()", "type(t).__name__", "expand(t)", "isinstance(t, (Relational, Expr))", "t.atoms(Symbol)", "diff(t, x)", "t.subs(x, 2)", "solve(t, x)", "t == parse_latex(latex(t), backend='lark')", "parse_latex(latex(t), backend='lark')"], 6)]

    def system(self):
        a = lambda: self.r.randint(-6, 9) or 1
        n = self.p(2, 2, 3)
        v = ["x", "y", "z"][:n]
        eqs = [f"Eq({' + '.join(f'{a()}*{w}' for w in v)}, {a()})" for _ in range(n)]
        if self.chance(.3):
            eqs[-1] = self.p("Eq(x**2 + y**2, 25)", "Eq(y, x**2 - 3)", "Eq(x*y, 6)", "Eq(y, 2*x + 1)", "Eq(y, abs(x))", "Eq(y, exp(x))")
        lines = [f"eqs = [{', '.join(eqs)}]", f"v = [{', '.join(v)}]", "s = solve(eqs, v)", "s"]
        return [*lines, *self.r.sample(["solve(eqs, v, dict=True)", "linsolve(eqs, *v)", "nonlinsolve(eqs, v)", "linear_eq_to_matrix(eqs, *v)", "[e.subs(s) for e in eqs] if isinstance(s, dict) else [e.subs(dict(zip(v, s[0]))) for e in eqs if s]", "latex(eqs)", "latex(s)", "nsolve(eqs, v, [1]*len(v))", "solve(eqs[0], y)", "[N(q) for q in s.values()] if isinstance(s, dict) else [tuple(N(q, 5) for q in t) for t in s]", "checksol(eqs[0], s) if isinstance(s, dict) else None", "Matrix(eqs[:1])", "solve(eqs[:1], v)", "eqs[0].lhs - eqs[0].rhs"], 5)]

    def polynomial(self):
        a = lambda: self.r.randint(-7, 7)
        roots = [self.p(*range(-5, 6)) for _ in range(self.p(2, 3, 3, 4))]
        f = self.p(" + ".join(f"{a()}*x**{i}" for i in range(self.p(3, 4, 5))), "expand(" + "*".join(f"(x - ({r}))" for r in roots) + ")", f"x**{self.p(3, 4)} - {self.k()}", f"expand((x**2 + {self.k()})*(x - {self.k()}))")
        return [f"f = {f}", f"g = x - ({self.p(*range(-3, 4))})", "f", *self.r.sample(["factor(f)", "div(f, g, x)", "quo(f, g, x)", "rem(f, g, x)", "roots(f, x)", "solve(f, x)", "real_roots(f)", "Poly(f, x).all_coeffs()", "discriminant(f, x)", "gcd(f, g)", "apart(1/f, x)", "nroots(f, n=5)", "Poly(f, x).count_roots()", "factor(f, extension=I)", "factor(f, extension=sqrt(2))", "f.subs(x, 1 + I).expand()", "Poly(f, x).LC()", "degree(f, x)", "factor_list(f)", "horner(f)", "solveset(f, x)", "solveset(f > 0, x, S.Reals)", "solve_poly_inequality(Poly(f, x), '>=')", "sturm(f)", "f.coeff(x, 2)", "f.as_coefficients_dict()", "latex(factor(f))", "minimal_polynomial(sqrt(2) + sqrt(3), x)", "resultant(f, g, x)", "Poly(f, x).eval(3)", "cancel(f/g)", "limit(f/g, x, oo)", "RootOf(Poly(f, x), 0)", "Poly(f, x).ground_roots()", "reduced(f, [g], x)", "terms_gcd(f)", "sqf_list(f)"], 7)]

    def value(self):
        """Exact values, decimals and rounding."""
        q = self.p(f"{self.r.randint(-12, 12)}*pi/{self.p(2, 3, 4, 6, 12, 5)}", f"{self.k()}", f"Rational({self.k()}, {self.k()})", f"sqrt({self.k()})", "I", "E", "0.5", f"{self.k()}.{self.k()}")
        c = self.p(f"{self.k()} + {self.k()}*I", f"sqrt(3) - I", f"({self.k()} - I)/(1 + {self.k()}*I)", f"exp(I*pi/{self.k()})", f"(1 + I)**{self.k()}", f"sqrt(-{self.k()})")
        return [f"q = {q}", f"c = {c}", *self.r.sample(["sin(q)", "cos(q)", "tan(q)", "sec(q)", "cot(q)", "asin(sin(q))", "atan(q)", "N(q, 4)", "round(N(q), 2)", "nsimplify(N(q), [pi])", "nsimplify(N(q), [pi], tolerance=0.001)", "nsimplify(0.333, tolerance=0.01)", "Rational('0.25')", "Rational(0.25)", "Rational(0.1)", "Rational(str(0.1))", "Float('3.20e4', 3)", "deg(q)", "rad(q)", "log(q)", "log(8, 2)", "log(100, 10)", "exp(log(q))", "sqrt(q**2)", "abs(q)", "sign(q)", "floor(q)", "ceiling(q)", "q**2", "1/q", "q**Rational(1, 3)", "real_root(-8, 3)", "cbrt(-8)", "root(q, 3)", "latex(N(q, 3))", "latex(Float('1.50'))", "latex(3.0*x)", "str(N(pi, 30))", "N(q).round(1)", "int(N(q)) if q.is_real else None" if self.chance(.2) else "S(1)/3 + 0.5",
            "abs(c)", "arg(c)", "re(c), im(c)", "conjugate(c)", "expand(c)", "simplify(c)", "c.expand(complex=True)", "expand_complex(c**2)", "c.as_real_imag()", "N(c)", "c*conjugate(c)", "latex(c)", "solve(x**2 - c, x)", "polar_lift(c)", "c.rewrite(exp)", "c.is_real", "radsimp(1/c)", "sqrtdenest(sqrt(5 + 2*sqrt(6)))", "simplify(sin(q)**2 + cos(q)**2)", "prime(10), isprime(91), factorint(360)", "gcd(24, 36), lcm(4, 6)", "divisors(28)", "igcd(12, 18)", "Mod(17, 5)", "binomial(7, 3)"], 9)]

    def rarer(self):
        k = self.k
        return self.p(
            lambda: ["from sympy.physics.units import meter, second, kilogram, newton, joule, kilometer, hour, gram, centimeter, minute, convert_to", f"q = {k()}*{self.p('newton', 'joule', 'kilometer/hour', 'newton*meter', 'gram*centimeter/second**2', 'joule/kilogram')}", f"convert_to(q, {self.p('[kilogram, meter, second]', '[newton, meter]', '[meter, second]', '[joule, kilogram]', '[kilometer, hour]', '[gram, centimeter, minute]')})", "latex(q)", "q.subs({meter: 1, second: 1})"],
            lambda: [f"T = Triangle(Point({k()}, 0), Point(0, {k()}), Point(-{k()}, -{k()}))", "T.medians", "T.centroid", "T.altitudes", "T.circumcircle", f"C = Circle(Point({k()}, 1), {k()})", f"C.tangent_lines(Point({k()}, -{k()}))", f"C.intersection(Line(Point(0, 0), Point({k()}, {k()})))", "C.equation()"],
            lambda: ["from sympy.stats import FiniteRV, P, E as mean, variance, density, std, cdf", f"X = FiniteRV('X', {{{k()}: Rational(1, 4), -{k()}: Rational(1, 2), 0: Rational(1, 4)}})", "mean(X)", f"P(X > {self.p(0, 1, 2)})", "variance(X)", "std(X)", "density(X).dict", f"mean({k()}*X + {k()})", "P(Eq(X, 0))", "cdf(X)"],
            lambda: [f"eqs = [x**2 + y**2 - {k()}{k()}, y - {self.p('x', 'x**2', 'exp(x)', 'sin(x)')}]", "nsolve(eqs, [x, y], [1, 1])", "nsolve(eqs, [x, y], [1, 2], prec=20)", "nsolve(eqs, (x, y), (1, 1), dict=True)"],
            lambda: ["y = Function('y')", f"e = y(n + 1) - {self.p('2', '3', 'n', 'Rational(1, 2)')}*y(n) - {self.p('0', '1', 'n', '2**n')}", "rsolve(e, y(n))", f"rsolve(e, y(n), {{y(0): {k()}}})", f"rsolve(y(n + 2) - {k()}*y(n + 1) - {k()}*y(n), y(n), {{y(0): 0, y(1): 1}})"],
            lambda: ["from sympy.simplify.fu import fu, TR8, TR10, TR5, TR11, TR2i, TR7", f"f = {self.p('sin(x)**4 - cos(x)**4', 'sin(x)*cos(x)', '1 - 2*sin(x)**2', 'tan(x) + cot(x)', 'sin(2*x)/(1 + cos(2*x))', 'cos(x)**2 + sin(2*x)', 'sin(x + y) + sin(x - y)', '(1 - cos(x)**2)/sin(x)')}", "fu(f)", "TR8(f)", "TR10(f)", "TR5(f)", "TR11(f)", "TR2i(f)", "TR7(f)", "fu(f, measure=count_ops)", "simplify(f - fu(f))"],
            lambda: ["from sympy.printing.latex import LatexPrinter", "class Own(LatexPrinter):\n" + "".join(self.r.sample([
                "    def _print_Mul(self, expr):\n        return ' \\\\cdot '.join(self.parenthesize(a, 50) for a in expr.args)\n",
                "    def _print_Mul(self, expr):\n        return '[' + super()._print_Mul(expr) + ']'\n",
                "    def _print_Rational(self, expr):\n        return '%s/%s' % (expr.p, expr.q)\n",
                "    def _print_Integer(self, expr):\n        return '<%d>' % expr.p\n",
                "    def _print_Float(self, expr):\n        return '%.2f' % float(expr)\n",
                "    def _print_Add(self, expr, order=None):\n        return ' + '.join(self._print(a) for a in expr.args)\n",
                "    def _print_Pow(self, expr):\n        return '%s^{%s}' % (self.parenthesize(expr.base, 60), self._print(expr.exp))\n",
                "    def _print_Function(self, expr, exp=None):\n        s = expr.func.__name__ + '(' + ', '.join(self._print(a) for a in expr.args) + ')'\n        return s if exp is None else s + '^{%s}' % exp\n",
                "    def _print_sin(self, expr, exp=None):\n        return 'SIN' + (exp or '') + self._print(expr.args[0])\n",
                "    def _print_Symbol(self, expr, style='plain'):\n        return '{' + expr.name + '}'\n",
                "    def _print_NumberSymbol(self, expr):\n        return 'const'\n",
                "    def _print_Tuple(self, expr):\n        return 'tuple'\n",
                "    def _print_list(self, expr):\n        return '; '.join(self._print(a) for a in expr)\n",
            ], self.p(1, 1, 2, 3))), "d = Own()", *[f"d.doprint({t})" for t in self.r.sample([f"{k()}*x*(x + {k()}) + Rational({k()}, 7)*y", "sin(x)**2/2", "Eq(f(x), x**2/3)", "1/x", "x**-2*y", "-x*Rational(1, 2)", "[x, Rational(1, 2), 2.5]", "Matrix([[1, x], [2.5, x*y]])", "Integral(x*sin(2*x)/3, (x, 0, pi))", "Derivative(f(x)*x, x)", "(x + 1)*(x - 2)/(3*x)", "sqrt(2)*x/2", "exp(2*x) + E", "(x, y*2)", "Interval(0, Rational(1, 2))", "Piecewise((x*2, x > 1), (Rational(1, 2), True))", "Limit(sin(x)/x, x, 0)", "Sum(2*n, (n, 1, 5))", "log(x)**2 + 3.14159", "f(x)**2", "2**x*3", "x*2.50", "Abs(-2*x)", "FiniteSet(1, x*2)", "And(x > 1, y*2 < 3)", "cos(x)**-1", "Pow(3, -1, evaluate=False)", "Mul(2, 3, evaluate=False)", "fourier_series(x, (x, -pi, pi))", "fps(exp(x))", "Ne(x, y)"], 8)]],
            lambda: [PARSER, "TR = standard_transformations + (implicit_multiplication_application, convert_xor)", f"a = parse_expr({self.p('log(0.25)', '400e^(ln(0.75)t)', 'ln(0.5)/3', 'log(2.5) x', 'sqrt(0.25)', 'sin(0.5)', 'log(10, 0.1)')!r}, local_dict={{'e': E, 'ln': log}}, transformations=TR)", "a", "srepr(a)", "latex(a)", "a.subs(x, 1)", "nsimplify(a)", "a.free_symbols"],
        )()

    def change(self):
        """Rates, growth, differential equations, Newton's method, curves."""
        k = self.k
        return self.p(
            lambda: ["r = Function('r')(t)", f"V = {self.p('4*pi*r**3/3', 'pi*r**2*5', 'r**2', 'sqrt(r**2 + 25)', 'pi*r**2*r/3')}", "D = diff(V, t)", "D", f"D.subs(diff(r, t), {k()}).subs(r, {k()})", f"solve(Eq(D, {k()}), diff(r, t))", "latex(D)", "D.free_symbols", "D.atoms(Derivative)"],
            lambda: ["y = Function('y')", f"e = Eq(y(x).diff(x), {self.p(f'{k()}*y(x)', f'x*y(x)', f'x/y(x)', f'{k()} - y(x)', f'y(x)*(1 - y(x)/{k()})', f'-2*x*y(x) + x', 'y(x)**2', 'sin(x)', 'exp(-y(x))', 'x + y(x)')})", "s = dsolve(e, y(x))", "s", "checkodesol(e, s)", f"dsolve(e, y(x), ics={{y(0): {k()}}})", "classify_ode(e, y(x))", "latex(s)", "latex(e)"],
            lambda: ["y = Function('y')", f"e = Eq(y(x).diff(x, 2) + {k()}*y(x).diff(x) + {k()}*y(x), {self.p('0', 'x', 'exp(x)', 'sin(x)')})", "s = dsolve(e)", "s", "checkodesol(e, s)", f"dsolve(e, ics={{y(0): 1, y(x).diff(x).subs(x, 0): {k()}}})", "s.rhs.free_symbols", "latex(s)"],
            lambda: [f"f = {self.p(f'x**2 - {k()}', f'x**3 - x - {k()}', 'cos(x) - x', 'exp(x) - 3', f'log(x) - 1')}", "u = [1.0]", "for i in range(4):\n    u.append(N(u[-1] - (f/diff(f, x)).subs(x, u[-1])))", "u", "nsolve(f, x, 1)", "solve(f, x)", "[N(w, 6) for w in solve(f, x)]"],
            lambda: [f"X, Y = {self.p('cos(t), sin(t)', f't**2, t**3', f'{k()}*cos(t), {k()}*sin(t)', 't - sin(t), 1 - cos(t)', 'exp(t), t', '2*t + 1, t**2')}", "simplify(diff(Y, t)/diff(X, t))", "simplify(sqrt(diff(X, t)**2 + diff(Y, t)**2))", "integrate(simplify(sqrt(diff(X, t)**2 + diff(Y, t)**2)), (t, 0, 1))", "solve(Eq(X, 1), t)", "[(X.subs(t, w), Y.subs(t, w)) for w in (0, pi/2, 1)]", "simplify(diff(simplify(diff(Y, t)/diff(X, t)), t)/diff(X, t))"],
            lambda: [f"A = {k()}00*(1 + Rational({k()}, 100)/{self.p(1, 4, 12)})**({self.p(1, 4, 12)}*t)", "A", "N(A.subs(t, 5), 6)", f"solve(Eq(A, {k()}000), t)", f"N(solve(Eq(A, {k()}000), t)[0], 4)", "diff(A, t)", "limit(A, t, 0)", "latex(A)", f"nsolve(A - {k()}000, t, 10)"],
            lambda: [f"f = Piecewise(({self.shape()[0].replace('^', '**') if self.chance(0) else self.p('x**2', '2*x + 1', 'sin(x)', '1/x')}, x < {self.p(0, 1, 2)}), ({self.p('x', '3', 'exp(x)', 'x + a')}, True))", "f", "f.subs(x, 1)", "limit(f, x, 1, '-')", "limit(f, x, 1, '+')", "diff(f, x)", "integrate(f, x)", "integrate(f, (x, 0, 3))", "latex(f)", "solve(f - 1, x)", "piecewise_fold(f*x)", "solve(limit(f, x, 1, '-') - limit(f, x, 1, '+'), a)", "f.args", "simplify(f)"],
        )()


KINDS = ["rarer", "latex_", "latex_", "system", "polynomial", "value", "change", "check", "check", "check", "relation", "relation", "intervals", "graph", "derivative", "integral", "integral", "identity", "matrix", "quantity", "sequence", "figure", "chance_", "printed", "unevaluated"]
SYMBOLS = "x y z t n k a h u p".split()


def problem(seed, kinds):
    s = Homework(seed)
    kind = s.p(*kinds)
    lines = getattr(s, kind)()
    made = set(re.findall(r"(?m)^(\w+) = ", "\n".join(lines)))
    symbols = [w for w in SYMBOLS if w not in made]
    first = [f"{', '.join(symbols)} = symbols('{' '.join(symbols)}')"]
    return kind, [["import", "*"], *(["run", line] for line in first + lines)]


def make(job):
    """Without the statements that SymPy did not reach in time."""
    kind, steps, want = whole(job)
    return kind, steps[:1 + len(want)], want


whole = fuzz_objects.make
fuzz_objects.problem, fuzz_objects.make, fuzz_objects.KINDS = problem, make, KINDS

if __name__ == "__main__":
    fuzz_objects.main()
